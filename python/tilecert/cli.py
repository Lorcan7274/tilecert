#!/usr/bin/env python3
"""Unified thin `tilecert` CLI backed 100% by native `tilecert-lean` (zero Python in the verification TCB).

Python handles only outer-loop developer ergonomics:
  - `.cu` / `.hip` compilation with DWARF `-lineinfo` (`nvcc`/`hipcc`/`clang++`) (`tilecert.toolchain`)
  - Binary unpacking (`cuobjdump --dump-ptx`, `llvm-objdump -d`) (`tilecert.binaries`)
  - Output formatting, ownership attribution & SARIF merging (`tilecert.render`)
  - Triton `.ttgir` capture & offline compilation (`tilecert.triton_audit`)
  - Regression diffing (`tilecert.diff`) & diff-only baseline gating (`tilecert.baseline`)
  - Drop-in `nvcc` / `hipcc` build wrapper (`tilecert wrap <nvcc|hipcc>`)
"""

from __future__ import annotations

import argparse
import concurrent.futures
import glob
import hashlib
import json
import os
import re
import shutil  # noqa: F401 (re-exported for test monkeypatching)
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from tilecert import __version__
from tilecert.binaries import (
    AMD_BIN_EXTS as AMD_BIN_EXTS,
    NVIDIA_BIN_EXTS as NVIDIA_BIN_EXTS,
    _detect_amdgpu_elf_arch as _detect_amdgpu_elf_arch,
    _disassemble_binary_to_sass as _disassemble_binary_to_sass,
    _extract_hip_code_objects as _extract_hip_code_objects,
    _extract_sass_smem_ops as _extract_sass_smem_ops,
    _is_rocm_binary as _is_rocm_binary,
    _normalize_rocm_arch as _normalize_rocm_arch,
    _parse_clang_offload_bundle as _parse_clang_offload_bundle,
    _select_rocm_code_objects as _select_rocm_code_objects,
    _split_cuobjdump_ptx as _split_cuobjdump_ptx,
    _unpack_binary as _unpack_binary,
    parse_sass_smem_ops as parse_sass_smem_ops,
)
from tilecert.diff import (
    cmd_diff as cmd_diff,
    compare_audit_reports as compare_audit_reports,
    compare_ptx_reports as compare_ptx_reports,
)
from tilecert.lean_runner import (
    BUNDLED_LEAN_CLI as BUNDLED_LEAN_CLI,
    LEAN_CLI as LEAN_CLI,
    REPO_ROOT as REPO_ROOT,
    _delegate_lean as _delegate_lean,
    _find_lean_cli as _find_lean_cli,
    _is_executable_file as _is_executable_file,
    _lean_cli_missing_msg as _lean_cli_missing_msg,
    _resolve_repo_root as _resolve_repo_root,
    _run_lean_audit as _run_lean_audit,
    _split_eq_flags as _split_eq_flags,
    available_cpus as available_cpus,
    main_lean_proxy as main_lean_proxy,
)
from tilecert.render import (
    _annotate_ownership as _annotate_ownership,
    _classify_site_ownership as _classify_site_ownership,
    _detect_triton_artifact_provenance as _detect_triton_artifact_provenance,
    _is_cdna4_narrow_2way_conflict as _is_cdna4_narrow_2way_conflict,
    _is_parametric_always_conflict as _is_parametric_always_conflict,
    _normalize_uri as _normalize_uri,
    _print_lean_summary as _print_lean_summary,
    merge_sarif_docs as merge_sarif_docs,
)
from tilecert.toolchain import (
    _MINIMAL_CUDA_SHIM as _MINIMAL_CUDA_SHIM,
    _MINIMAL_HIP_SHIM as _MINIMAL_HIP_SHIM,
    _auto_torch_include_dirs as _auto_torch_include_dirs,
    _clang_candidates as _clang_candidates,
    _cuobjdump_candidates as _cuobjdump_candidates,
    _darwin_sdk_flags as _darwin_sdk_flags,
    _detect_ptx_arch as _detect_ptx_arch,
    _find_tool as _find_tool,
    _format_compile_error as _format_compile_error,
    _hipcc_candidates as _hipcc_candidates,
    _llvm_objdump_candidates as _llvm_objdump_candidates,
    _load_compile_commands_flags as _load_compile_commands_flags,
    _nvcc_candidates as _nvcc_candidates,
    _nvdisasm_candidates as _nvdisasm_candidates,
    _ptxas_candidates as _ptxas_candidates,
    _read_head as _read_head,
    _which_excluding as _which_excluding,
    compile_cu_to_ptx as compile_cu_to_ptx,
    compile_cu_to_sass as compile_cu_to_sass,
    compile_hip_to_asm as compile_hip_to_asm,
    compile_ptx_to_sass as compile_ptx_to_sass,
)
from tilecert.triton_audit import (
    _collect_triton_artifacts as _collect_triton_artifacts,
    _compile_triton_offline as _compile_triton_offline,
    _default_divisible_indices as _default_divisible_indices,
    _parse_triton_kv as _parse_triton_kv,
    _resolve_triton_target_spec as _resolve_triton_target_spec,
    cmd_audit_triton as cmd_audit_triton,
)

__all__ = [
    "AUDIT_EXTS",
    "AMD_BIN_EXTS",
    "BUNDLED_LEAN_CLI",
    "LEAN_CLI",
    "NVIDIA_BIN_EXTS",
    "REPO_ROOT",
    "cmd_audit",
    "cmd_audit_triton",
    "cmd_diff",
    "compare_audit_reports",
    "compare_ptx_reports",
    "compile_cu_to_ptx",
    "compile_cu_to_sass",
    "compile_hip_to_asm",
    "compile_ptx_to_sass",
    "main",
    "main_lean_proxy",
    "merge_sarif_docs",
    "parse_sass_smem_ops",
]

AUDIT_EXTS = (".cu", ".hip", ".ptx", ".sass", ".s", ".amdgcn", ".ttgir", ".spv")

GRID_FILENAMES = (".tilecert-grid.json", "tilecert-grid.json")
_SKIP_GRID_DIRS = {
    ".git", ".venv", "venv", "node_modules", ".lake", "__pycache__",
    "build", "dist", "third_party", "target", "cmake-build-debug", "cmake-build-release",
}
_HOST_CONTAINER_EXTS = (".a", ".so", ".o")
_GPU_DEVICE_MARKERS = (
    b".nv_fatbin",
    b"__nv_relfatbin",
    b".nv.info",
    b"__CLANG_OFFLOAD_BUNDLE__",
    b".hip_fatbin",
)


def _has_gpu_device_code(path: str) -> bool:
    """Fast pure-Python check for embedded CUDA/ROCm device code in `.a`/`.so`/`.o` archives."""
    try:
        with open(path, "rb") as fh:
            head = fh.read(64)
            if len(head) >= 20 and head[:4] == b"\x7fELF":
                e_machine = int.from_bytes(head[18:20], "little")
                if e_machine in (0xBE, 0xE0):  # EM_CUDA / EM_AMDGPU
                    return True
            if head.startswith(b"CCOB") or any(m in head for m in _GPU_DEVICE_MARKERS):
                return True
            tail = head[-32:]
            while True:
                chunk = fh.read(1 << 20)
                if not chunk:
                    return False
                buf = tail + chunk
                if any(m in buf for m in _GPU_DEVICE_MARKERS):
                    return True
                tail = chunk[-32:]
    except OSError:
        return False


def _discover_grid_files(raw_targets: List[str]) -> List[str]:
    found: List[str] = []
    seen = set()
    for t in raw_targets:
        matched = glob.glob(t, recursive=True) if any(ch in t for ch in "*?[") else [t]
        for p in matched:
            if os.path.isdir(p):
                for root, dnames, fnames in os.walk(p):
                    dnames[:] = sorted(d for d in dnames if d not in _SKIP_GRID_DIRS)
                    for fn in sorted(fnames):
                        if fn in GRID_FILENAMES:
                            fp = os.path.join(root, fn)
                            rp = os.path.realpath(fp)
                            if rp not in seen:
                                seen.add(rp)
                                found.append(fp)
            elif os.path.isfile(p) and os.path.basename(p) in GRID_FILENAMES:
                rp = os.path.realpath(p)
                if rp not in seen:
                    seen.add(rp)
                    found.append(p)
    return found


def _is_auditable_filename(fn: str, include_bins: bool = True) -> bool:
    low = fn.lower()
    exts = AUDIT_EXTS + (NVIDIA_BIN_EXTS + AMD_BIN_EXTS if include_bins else ())
    return low.endswith(exts) or (include_bins and ".so." in low)


def _expand_targets(raw_targets: List[str], include_bins: bool = True) -> List[str]:
    files: List[str] = []
    seen = set()
    for t in raw_targets:
        matched = glob.glob(t, recursive=True) if any(ch in t for ch in "*?[") else [t]
        for p in matched:
            if os.path.isdir(p):
                for root, dnames, fnames in os.walk(p):
                    dnames[:] = sorted(d for d in dnames if d not in _SKIP_GRID_DIRS)
                    for fn in sorted(fnames):
                        if _is_auditable_filename(fn, include_bins=include_bins):
                            fp = os.path.join(root, fn)
                            low_fn = fn.lower()
                            if (low_fn.endswith(_HOST_CONTAINER_EXTS) or ".so." in low_fn) and not _has_gpu_device_code(fp):
                                continue
                            rp = os.path.realpath(fp)
                            if rp not in seen:
                                seen.add(rp)
                                files.append(fp)
            elif os.path.isfile(p):
                rp = os.path.realpath(p)
                if rp not in seen:
                    seen.add(rp)
                    files.append(p)
    return files


def cmd_audit(argv: List[str], prog: str = "tilecert audit") -> int:
    p = argparse.ArgumentParser(
        prog=prog,
        description="Audit GPU kernels, binaries, and headers (.cu, .hip, .ptx, .sass, .s, .amdgcn, .ttgir, .cubin, .so, .hsaco, .cuh, or dirs).",
    )
    p.add_argument("targets", nargs="+", help="Files, globs, or directories")

    g_comp = p.add_argument_group("Compilation")
    g_comp.add_argument("--arch", default="auto", help="Target arch (auto, sm_80, sm_90a, sm_100a, sm_120, gfx942, gfx950)")
    g_comp.add_argument("--compiler", default="auto", choices=["auto", "nvcc", "clang", "hipcc"])
    g_comp.add_argument("--std", default="c++20")
    g_comp.add_argument("-I", "--include", action="append", default=[])
    g_comp.add_argument("-D", "--define", action="append", default=[])
    g_comp.add_argument("--compile-commands", default=None, help="Path to CMake compile_commands.json for per-file -I/-D flags")
    g_comp.add_argument("--sass", action="store_true", help="Audit compiled NVIDIA SASS (compile .cu/.ptx via nvcc/ptxas or force SASS on .cubin/.so)")

    g_filt = p.add_argument_group("Filtering")
    g_filt.add_argument("--hot-only", action="store_true", help="Report only loop-hot bank conflicts")
    g_filt.add_argument("--first-party-only", action="store_true", help="Omit vendor CUB/Thrust/rocPRIM template kernels")
    g_filt.add_argument("--user-only", action="store_true", help="Omit compiler-lowered Triton/Inductor conflicts from counts and reports")

    g_ana = p.add_argument_group("Analysis")
    g_ana.add_argument("--suggest-fix", dest="suggest_fix", action="store_true", default=True, help="Synthesize verified swizzle/padding fixes (default: on)")
    g_ana.add_argument("--no-suggest-fix", dest="suggest_fix", action="store_false", help="Disable fix synthesis")
    g_ana.add_argument("--check-global", action="store_true", help="Report uncoalesced global memory accesses")
    g_ana.add_argument("--check-overflow", dest="check_overflow", action="store_true", default=True, help="Check address-sink 32-bit integer overflow, shift UB, and address div-by-zero (default: on)")
    g_ana.add_argument("--no-check-overflow", dest="check_overflow", action="store_false", help="Disable address-sink overflow / shift-UB / div-by-zero checks")
    g_ana.add_argument("--lint", dest="lint", action="store_true", default=False, help="Enable opt-in heuristic ISA performance lints (ACCIDENTAL-FP64, HOT-INT-DIV, NUMERIC-SLOWPATH, FP16-DEVEC)")
    g_ana.add_argument("--strict", action="store_true", help="Fail on unverified/opaque memory sites")
    g_ana.add_argument("--assume", action="append", default=[], help="Symbolic assumption: name=val or name%%mod=0")

    g_out = p.add_argument_group("Output & CI")
    g_out.add_argument("--emit-cert", default=None, help="Output .lean certificate file or directory")
    g_out.add_argument("--json", default=None, help="Write JSON audit report to path")
    g_out.add_argument("--sarif", default=None, help="Write SARIF 2.1.0 report to path")
    g_out.add_argument("--baseline", default=None, help="Diff-only baseline JSON (exit 1 only on new findings)")
    g_out.add_argument("--quiet", "-q", action="store_true", help="Suppress per-kernel stdout summaries")
    g_out.add_argument("--fail-on-conflict", action="store_true", help="Exit 1 on bank conflicts in addition to hard errors")
    g_out.add_argument(
        "-j", "--jobs", type=int, default=0,
        help="Parallel worker threads for multi-file audits (default: auto, up to 4; pass 1 for serial)",
    )
    args = p.parse_args(argv)

    lean_cli = _find_lean_cli()
    if not lean_cli:
        print(_lean_cli_missing_msg(), file=sys.stderr)
        return 2

    baseline_doc: Any = None
    if args.baseline:
        from tilecert.baseline import load_baseline
        try:
            baseline_doc = load_baseline(args.baseline)
        except (OSError, json.JSONDecodeError, ValueError) as exc:
            print(f"ERROR: failed to load --baseline '{args.baseline}': {exc}", file=sys.stderr)
            return 2

    for t in args.targets:
        if not any(ch in t for ch in "*?[") and not os.path.exists(t):
            print(f"ERROR: target not found: {t}", file=sys.stderr)
            return 2

    grid_files = _discover_grid_files(args.targets)
    grid_set = {os.path.realpath(gf) for gf in grid_files}
    expanded = [f for f in _expand_targets(args.targets) if os.path.realpath(f) not in grid_set]
    header_files = [f for f in expanded if f.lower().endswith((".cuh", ".hpp", ".h", ".py"))]
    header_set = {os.path.realpath(hf) for hf in header_files}
    files = [f for f in expanded if os.path.realpath(f) not in header_set]
    bad_explicit = [f for f in files if not _is_auditable_filename(os.path.basename(f), include_bins=True)]
    if bad_explicit:
        print(f"ERROR: unsupported file type(s): {', '.join(bad_explicit)}", file=sys.stderr)
        return 2
    if not files and not grid_files and not header_files:
        print(f"ERROR: no auditable targets matched: {args.targets}", file=sys.stderr)
        return 2

    base_dir = os.getcwd()
    all_json: List[Dict[str, Any]] = []
    sarif_docs: List[Tuple[Dict[str, Any], str]] = []
    total_err = total_conf = total_fixes = compile_errors = 0

    def _file_size_safe(p: str) -> int:
        try:
            return os.path.getsize(p)
        except OSError:
            return 0

    file_sizes = [_file_size_safe(p) for p in files]
    total_file_bytes = max(1, sum(file_sizes))
    cpus = available_cpus()
    max_jobs = args.jobs if args.jobs > 0 else min(4, cpus)
    active_jobs = min(max_jobs, max(1, len(files)))
    base_lean_threads = max(1, cpus // active_jobs)

    def _threads_for_file(idx: int) -> int:
        if active_jobs <= 1:
            return cpus
        sz = file_sizes[idx]
        if sz >= 2 * 1024 * 1024:
            prop = (cpus * sz + total_file_bytes - 1) // total_file_bytes
            return min(cpus, max(base_lean_threads, prop))
        return base_lean_threads

    with tempfile.TemporaryDirectory(prefix="tilecert_audit_") as tmpdir:
        def _process_one_file(idx: int, fpath: str):
            low = fpath.lower()
            jobs: List[Tuple[str, str, str]] = []
            sass_ops: Optional[Dict[str, Dict[str, int]]] = None
            file_json: List[Dict[str, Any]] = []
            file_sarif: List[Tuple[Dict[str, Any], str]] = []
            file_stderr: List[str] = []
            file_print: List[Tuple[str, Any]] = []
            file_compile_errors = 0
            if low.endswith(".cu"):
                cc_inc, cc_def, cc_std = _load_compile_commands_flags(args.compile_commands, fpath)
                if args.sass:
                    out_sass = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.sass")
                    ok, ea, err = compile_cu_to_sass(
                        fpath, out_sass, args.arch, args.compiler,
                        cc_std or args.std, cc_inc + args.include, cc_def + args.define,
                    )
                    if not ok:
                        file_stderr.append(f"[FAIL] {fpath}: CUDA->SASS compilation failed:\n{err}")
                        file_json.append({"source_file": fpath, "ok": False, "compile_error": err, "kernels": []})
                        return file_json, file_sarif, file_stderr, file_print, 1
                    jobs = [("audit-sass", out_sass, ea)]
                else:
                    out_ptx = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.ptx")
                    ok, ea, err = compile_cu_to_ptx(
                        fpath, out_ptx, args.arch, args.compiler,
                        cc_std or args.std, cc_inc + args.include, cc_def + args.define,
                    )
                    if not ok:
                        file_stderr.append(f"[FAIL] {fpath}: CUDA->PTX compilation failed:\n{err}")
                        file_json.append({"source_file": fpath, "ok": False, "compile_error": err, "kernels": []})
                        return file_json, file_sarif, file_stderr, file_print, 1
                    jobs = [("audit-ptx", out_ptx, ea)]
            elif low.endswith(".hip"):
                out_s = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.s")
                cc_inc, cc_def, cc_std = _load_compile_commands_flags(args.compile_commands, fpath)
                ok, ea, err = compile_hip_to_asm(
                    fpath, out_s, args.arch, args.compiler,
                    cc_std or args.std, cc_inc + args.include, cc_def + args.define,
                )
                if not ok:
                    file_stderr.append(f"[FAIL] {fpath}: HIP->AMDGPU compilation failed:\n{err}")
                    file_json.append({"source_file": fpath, "ok": False, "compile_error": err, "kernels": []})
                    return file_json, file_sarif, file_stderr, file_print, 1
                jobs = [("audit-amdgpu", out_s, ea)]
            elif low.endswith(".ptx"):
                if args.sass:
                    out_sass = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.sass")
                    ok, ea, err = compile_ptx_to_sass(fpath, out_sass, args.arch)
                    if not ok:
                        file_stderr.append(f"[FAIL] {fpath}: PTX->SASS assembly failed:\n{err}")
                        file_json.append({"source_file": fpath, "ok": False, "compile_error": err, "kernels": []})
                        return file_json, file_sarif, file_stderr, file_print, 1
                    jobs = [("audit-sass", out_sass, ea)]
                else:
                    ea = _detect_ptx_arch(_read_head(fpath, 8192)) if args.arch == "auto" else args.arch
                    jobs = [("audit-ptx", fpath, ea)]
            elif low.endswith(".sass"):
                jobs = [("audit-sass", fpath, args.arch)]
            elif low.endswith((".s", ".amdgcn")):
                jobs = [("audit-amdgpu", fpath, args.arch)]
            elif low.endswith(".ttgir"):
                jobs = [("audit-ttgir", fpath, args.arch)]
            elif low.endswith(".spv"):
                jobs = [("audit-spirv", fpath, args.arch)]
            elif low.endswith(NVIDIA_BIN_EXTS + AMD_BIN_EXTS) or ".so." in low:
                jobs, err = _unpack_binary(fpath, tmpdir, idx, args.arch, prefer_sass=args.sass)
                if (low.endswith(NVIDIA_BIN_EXTS) or ".so." in low) and not any(sub == "audit-sass" for sub, _, _ in jobs):
                    sass_ops = _extract_sass_smem_ops(fpath)
                if err:
                    file_stderr.append(f"[FAIL] {fpath}: {err}")
                    file_json.append({"source_file": fpath, "ok": False, "compile_error": err, "kernels": []})
                    return file_json, file_sarif, file_stderr, file_print, 1
                if not jobs and sass_ops:
                    rec = {"source_file": fpath, "kernels": [], "sass_smem_ops": sass_ops}
                    file_json.append(rec)
                    file_print.append(("sass_only", (fpath, sass_ops)))
                    return file_json, file_sarif, file_stderr, file_print, 0

            for ji, (subcmd, artifact_path, eff_arch) in enumerate(jobs):
                cert_out: Optional[str] = None
                if args.emit_cert:
                    if len(files) == 1 and len(jobs) == 1 and args.emit_cert.endswith(".lean"):
                        Path(args.emit_cert).parent.mkdir(parents=True, exist_ok=True)
                        cert_out = args.emit_cert
                    else:
                        os.makedirs(args.emit_cert, exist_ok=True)
                        safe_stem = re.sub(r"[^A-Za-z0-9_]+", "_", Path(fpath).stem)
                        cert_out = os.path.join(args.emit_cert, f"{idx}_{safe_stem}_{ji}_cert.lean")
                rc, j_obj, s_obj, stderr_txt = _run_lean_audit(
                    lean_cli, subcmd, artifact_path,
                    arch=None if eff_arch == "auto" else eff_arch,
                    suggest_fix=args.suggest_fix, hot_only=args.hot_only,
                    strict=args.strict, assumes=args.assume,
                    cert_path=cert_out, want_sarif=bool(args.sarif and not args.baseline),
                    first_party_only=args.first_party_only,
                    check_global=args.check_global,
                    check_overflow=args.check_overflow,
                    lint=args.lint,
                    threads=_threads_for_file(idx),
                )
                if j_obj is None:
                    msg = f"tilecert-lean exited {rc}: {stderr_txt}"
                    file_stderr.append(f"[FAIL] {fpath}: {msg}")
                    file_json.append({"source_file": fpath, "ok": False, "compile_error": msg, "kernels": []})
                    file_compile_errors += 1
                    continue
                j_obj["source_file"] = fpath
                if sass_ops:
                    j_obj["sass_smem_ops"] = sass_ops
                    for k in j_obj.get("kernels") or []:
                        if isinstance(k, dict) and k.get("name") in sass_ops:
                            k["sass_smem_ops"] = sass_ops[k["name"]]
                art_prov = _detect_triton_artifact_provenance(fpath, artifact_path, prog=prog)
                _annotate_ownership(subcmd, j_obj, artifact_provenance=art_prov, sarif_obj=s_obj)
                file_json.append(j_obj)
                if s_obj is not None:
                    file_sarif.append((s_obj, fpath))
                file_print.append(("audit_res", (fpath, subcmd, j_obj, cert_out)))
            return file_json, file_sarif, file_stderr, file_print, file_compile_errors

        if len(files) > 1 and active_jobs > 1:
            ordered_results: List[Any] = [None] * len(files)
            # Schedule largest files first (LPT) so tail latency approaches the single largest file,
            # while still writing results into `ordered_results[idx]` for deterministic output order.
            submit_order = sorted(range(len(files)), key=lambda i: file_sizes[i], reverse=True)
            with concurrent.futures.ThreadPoolExecutor(max_workers=active_jobs) as pool:
                fut_map = {pool.submit(_process_one_file, idx, files[idx]): idx for idx in submit_order}
                for fut in concurrent.futures.as_completed(fut_map):
                    ordered_results[fut_map[fut]] = fut.result()
        else:
            ordered_results = [_process_one_file(idx, fp) for idx, fp in enumerate(files)]

        for file_json, file_sarif, file_stderr, file_print, file_ce in ordered_results:
            compile_errors += file_ce
            for em in file_stderr:
                print(em, file=sys.stderr)
            all_json.extend(file_json)
            sarif_docs.extend(file_sarif)
            for kind_p, payload in file_print:
                if kind_p == "sass_only":
                    if not args.quiet:
                        fp_s, sass_ops = payload
                        for sk, sd in sass_ops.items():
                            if sd.get("total", 0) > 0:
                                print(
                                    f"[SASS] {fp_s} :: {sk} LDS.32={sd['lds_32']} LDS.64={sd['lds_64']} LDS.128={sd['lds_128']} "
                                    f"STS.32={sd['sts_32']} STS.64={sd['sts_64']} STS.128={sd['sts_128']}"
                                )
                else:
                    fp_a, subcmd, j_obj, cert_out = payload
                    if not args.quiet:
                        ec, cc, fc = _print_lean_summary(
                            fp_a, subcmd, j_obj, check_global=args.check_global, user_only=args.user_only
                        )
                    else:
                        ec = sum(len(k.get("errors") or []) for k in (j_obj.get("kernels") or []) if isinstance(k, dict)) + len(j_obj.get("errors") or [])
                        if subcmd == "audit-ttgir":
                            if args.user_only:
                                cc = int(j_obj.get("user_layout_conflicts", 0))
                            else:
                                ttg_sites = j_obj.get("shared_allocs") or j_obj.get("sites") or []
                                cc = sum(1 for s in ttg_sites if isinstance(s, dict) and not s.get("bank_conflict_free", s.get("bcf", True)))
                        else:
                            cc = 0
                            for k in (j_obj.get("kernels") or []):
                                if isinstance(k, dict):
                                    kc_q = int(k.get("smem_sites_bank_conflicts", k.get("conflict_sites", k.get("lds_sites_bank_conflicts", 0))))
                                    if args.user_only:
                                        kc_q = max(0, kc_q - int(k.get("compiler_lowered_conflicts", 0)))
                                    cc += kc_q + sum(1 for ps in (k.get("parametric_sites") or []) if _is_parametric_always_conflict(ps))
                        fc = len(j_obj.get("suggested_fixes") or [])
                    total_err += ec
                    total_conf += cc
                    total_fixes += fc
                    if not args.quiet and cert_out and os.path.isfile(cert_out):
                        print(f"  EMITTED_CERT={cert_out}")

        # Explicit CuTe / C++ / Python headers passed directly to `tilecert audit`
        for hi, hf in enumerate(header_files):
            scan_cmd = [lean_cli, "scan", hf]
            if args.arch != "auto":
                scan_cmd += ["--arch", args.arch]
            scan_sarif_tmp: Optional[str] = None
            if args.sarif:
                scan_sarif_tmp = os.path.join(tmpdir, f"scan_{hi}.sarif")
                scan_cmd += ["--sarif-out", scan_sarif_tmp]
            rs = subprocess.run(scan_cmd, text=True, capture_output=True)
            if not args.quiet:
                if rs.stdout.strip():
                    print(rs.stdout.strip())
                if rs.stderr.strip():
                    print(rs.stderr.strip(), file=sys.stderr)
            all_json.append({"source": hf, "kind": "header-scan", "ok": rs.returncode == 0})
            if scan_sarif_tmp and os.path.isfile(scan_sarif_tmp):
                try:
                    raw_ss = Path(scan_sarif_tmp).read_text(encoding="utf-8")
                    if raw_ss.strip():
                        sarif_docs.append((json.loads(raw_ss), hf))
                except (OSError, json.JSONDecodeError):
                    pass
            if rs.returncode != 0:
                total_err += 1

    # Auto-discovered parametric swizzle grids (.tilecert-grid.json / tilecert-grid.json)
    for gf in grid_files:
        rg = subprocess.run([lean_cli, "check-parametric", "--grid-file", gf, "--json"], text=True, capture_output=True)
        try:
            gdoc = json.loads(rg.stdout) if rg.stdout.strip() else {"verified": False, "error": rg.stderr.strip()}
        except json.JSONDecodeError:
            gdoc = {"verified": False, "error": rg.stderr.strip() or rg.stdout.strip()}
        gdoc["source"] = gf
        all_json.append(gdoc)
        if gdoc.get("verified"):
            if not args.quiet:
                print(
                    f"[PASS] {gf} (parametric grid: {gdoc.get('points_checked', 0)} points verified, "
                    f"arch={gdoc.get('arch', '')}, width={gdoc.get('width', '')})"
                )
        else:
            total_err += 1
            ce = gdoc.get("counterexample")
            if isinstance(ce, dict):
                msg = (
                    f"parametric grid counterexample at param_n={ce.get('param_n')} "
                    f"{ce.get('swizzle')} (row={ce.get('row_bytes')}B): {ce.get('reason')}"
                )
            else:
                msg = str(gdoc.get("error", "parametric grid check failed"))
            if not args.quiet:
                print(f"[FAIL] {gf}: {msg}")
            sarif_docs.append((
                {
                    "runs": [{
                        "results": [{
                            "ruleId": "tilecert/parametric-grid-failure",
                            "level": "error",
                            "message": {"text": msg},
                            "locations": [{
                                "physicalLocation": {
                                    "artifactLocation": {"uri": gf},
                                    "region": {"startLine": 1},
                                }
                            }],
                        }]
                    }]
                },
                gf,
            ))

    if args.json:
        try:
            Path(args.json).parent.mkdir(parents=True, exist_ok=True)
            Path(args.json).write_text(
                json.dumps({"files": all_json, "compile_errors": compile_errors}, indent=2),
                encoding="utf-8",
            )
        except OSError as exc:
            print(f"ERROR: failed to write --json '{args.json}': {exc}", file=sys.stderr)
            return 2

    if args.baseline:
        from tilecert.baseline import diff_against_baseline, findings_to_sarif
        diff = diff_against_baseline(all_json, baseline_doc, hot_only=args.hot_only)
        if args.sarif:
            norm_new = []
            for f in diff["new_findings"]:
                fc = dict(f)
                if fc.get("source_file"):
                    fc["source_file"] = _normalize_uri(str(fc["source_file"]), base_dir, "")
                norm_new.append(fc)
            try:
                Path(args.sarif).parent.mkdir(parents=True, exist_ok=True)
                Path(args.sarif).write_text(
                    json.dumps(findings_to_sarif(norm_new, tool_version=__version__), indent=2),
                    encoding="utf-8",
                )
            except OSError as exc:
                print(f"ERROR: failed to write --sarif '{args.sarif}': {exc}", file=sys.stderr)
                return 2
        if not args.quiet:
            print(
                f"BASELINE_DIFF: new={len(diff['new_findings'])} resolved={len(diff['resolved_findings'])} "
                f"unchanged={diff['unchanged_count']} compile_errors={compile_errors}"
            )
        return 0 if (diff["passed"] and compile_errors == 0) else 1

    if args.sarif:
        merged = merge_sarif_docs(sarif_docs, base_dir)
        try:
            Path(args.sarif).parent.mkdir(parents=True, exist_ok=True)
            Path(args.sarif).write_text(json.dumps(merged, indent=2), encoding="utf-8")
        except OSError as exc:
            print(f"ERROR: failed to write --sarif '{args.sarif}': {exc}", file=sys.stderr)
            return 2

    if not args.quiet:
        p_bcf = p_cond = p_conf = 0
        total_compiler_conf = 0
        for doc in all_json:
            total_compiler_conf += int(doc.get("compiler_lowered_conflicts", 0))
            for k in doc.get("kernels") or []:
                if isinstance(k, dict):
                    total_compiler_conf += int(k.get("compiler_lowered_conflicts", 0))
                    for ps in k.get("parametric_sites") or []:
                        v = ps.get("verdict")
                        if v == "ALWAYS_BCF":
                            p_bcf += 1
                        elif v == "CONDITIONAL_BCF":
                            p_cond += 1
                        elif v == "ALWAYS_CONFLICT":
                            p_conf += 1
        param_sfx = f" param_bcf={p_bcf} param_cond={p_cond} param_conf={p_conf}" if (p_bcf + p_cond + p_conf) > 0 else ""
        comp_sfx = f" compiler_lowered={total_compiler_conf}" if total_compiler_conf > 0 else ""
        print(
            f"SUMMARY: files={len(files)} compile_errors={compile_errors} "
            f"errors={total_err} conflicts={total_conf}{comp_sfx} verified_fixes={total_fixes}{param_sfx}"
        )
    if compile_errors > 0 or total_err > 0:
        return 1
    if args.fail_on_conflict and total_conf > 0:
        return 1
    return 0


def _cmd_wrap(argv: List[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print("Usage: tilecert wrap <nvcc|hipcc> [options] -- <compiler args...>")
        print("  Drop-in build interceptor for CMake/Ninja/Make.")
        print("\nOptions:")
        print("  --report-dir DIR        Directory for JSON reports (default: .tilecert_reports)")
        print("  --sass                  Audit compiled NVIDIA SASS (nvcc only)")
        print("  --strict                Exit 1 on errors or unverified sites")
        print("  --real-nvcc / --real-hipcc PATH  Explicit path to underlying compiler")
        return 0
    kind = argv[0]
    if kind not in ("nvcc", "hipcc"):
        print(f"ERROR: `tilecert wrap` expects `nvcc` or `hipcc`, got '{kind}'", file=sys.stderr)
        return 2
    return _cmd_wrap_compiler(argv[1:], kind)


def _cmd_wrap_compiler(argv: List[str], kind: str) -> int:
    is_hip = kind == "hipcc"
    env_key = "TILECERT_REAL_HIPCC" if is_hip else "TILECERT_REAL_NVCC"
    real_bin = os.environ.get(env_key)
    report_dir = os.environ.get("TILECERT_REPORT_DIR", ".tilecert_reports")
    strict = os.environ.get("TILECERT_STRICT", "0") == "1"
    use_sass = (not is_hip) and os.environ.get("TILECERT_SASS", "0") == "1"

    comp_args: List[str] = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--":
            comp_args.extend(argv[i + 1 :])
            break
        if a in ("--real-nvcc", "--real-hipcc") and i + 1 < len(argv):
            real_bin = argv[i + 1]
            i += 2
            continue
        if a == "--report-dir" and i + 1 < len(argv):
            report_dir = argv[i + 1]
            i += 2
            continue
        if a == "--strict":
            strict = True
            i += 1
            continue
        if a == "--sass" and not is_hip:
            use_sass = True
            i += 1
            continue
        comp_args.append(a)
        i += 1

    cands = _hipcc_candidates() if is_hip else _nvcc_candidates()
    if real_bin:
        tool = real_bin if os.path.isabs(real_bin) else shutil.which(real_bin)
        if not _is_executable_file(tool):
            print(f"ERROR: TileCert wrap-{kind}: real compiler '{real_bin}' not found or not executable", file=sys.stderr)
            return 2
    else:
        tool = _find_tool(env_key, cands)
    if not tool:
        print(f"ERROR: TileCert wrap-{kind} could not locate real `{kind}`", file=sys.stderr)
        return 2

    rc = subprocess.run([tool] + comp_args).returncode
    if rc != 0 or any(f in comp_args for f in ("--version", "-V", "--help", "-h", "-E", "-M", "-MM")):
        return rc

    inputs = [a for a in comp_args if a.endswith((".hip", ".cu", ".cuh"))]
    if not inputs:
        return 0
    lean_cli = _find_lean_cli()
    if not lean_cli:
        print(f"[TileCert wrap-{kind}] WARNING: tilecert-lean not found; skipping audit", file=sys.stderr)
        return 1 if strict else 0

    sidecar: List[str] = []
    skip_next = False
    for a in comp_args:
        if skip_next:
            skip_next = False
            continue
        if a in ("-o", "--output-file", "-MF", "-MT", "-MQ"):
            skip_next = True
            continue
        if a in ("-c", "-S", "-ptx", "--ptx", "-cubin", "--cubin", "-fatbin", "--genco", "-fgpu-rdc", "-dc", "-rdc=true", "-MD", "-MMD", "-MP"):
            continue
        if a.startswith("--output-file="):
            continue
        if a.startswith("-o") and len(a) > 2 and not a.startswith(("-offload", "-opt", "-obj", "-openmp")):
            continue
        sidecar.append(a)

    suf = ".s" if is_hip else (".cubin" if use_sass else ".ptx")
    with tempfile.NamedTemporaryFile(suffix=suf, delete=False) as tf:
        tmp_out = tf.name
    tmp_sass: Optional[str] = None
    try:
        if is_hip:
            scmd = [tool, "--cuda-device-only", "-S", "-gline-tables-only"] + sidecar + ["-o", tmp_out]
        elif use_sass:
            scmd = [tool, "-cubin", "-lineinfo"] + sidecar + ["-o", tmp_out]
        else:
            scmd = [tool, "-ptx", "-lineinfo"] + sidecar + ["-o", tmp_out]
        sres = subprocess.run(scmd, text=True, capture_output=True)
        if sres.returncode != 0 or not os.path.isfile(tmp_out):
            if strict:
                print(f"[TileCert wrap-{kind}] WARNING: sidecar IR emission failed for {inputs[0]}: {(sres.stderr or sres.stdout).strip()[:200]}", file=sys.stderr)
            return 0
        src_label = inputs[0]
        audit_target = tmp_out
        if is_hip:
            subcmd = "audit-amdgpu"
        elif use_sass:
            subcmd = "audit-sass"
            with tempfile.NamedTemporaryFile(suffix=".sass", delete=False) as stf:
                tmp_sass = stf.name
            ok_s, err_s = _disassemble_binary_to_sass(tmp_out, tmp_sass)
            if not ok_s:
                if strict:
                    print(f"[TileCert wrap-{kind}] WARNING: SASS disassembly failed for {src_label}: {err_s[:200]}", file=sys.stderr)
                return 0
            audit_target = tmp_sass
        else:
            subcmd = "audit-ptx"
        arch: Optional[str] = None
        if is_hip:
            for a in comp_args:
                if a.startswith("--offload-arch="):
                    arch = a.split("=", 1)[1].split(":")[0]
                    break
        elif not use_sass:
            arch = _detect_ptx_arch(_read_head(tmp_out, 8192))
        lrc, j_obj, _, _ = _run_lean_audit(lean_cli, subcmd, audit_target, arch, True, False, strict, [], None, False)
        if j_obj is None:
            return 0
        os.makedirs(report_dir, exist_ok=True)
        digest = hashlib.sha1((src_label + ":" + " ".join(comp_args)).encode()).hexdigest()[:10]
        safe_base = re.sub(r"[^A-Za-z0-9_.-]+", "_", os.path.basename(src_label))
        rep_path = os.path.join(report_dir, f"{safe_base}.{digest}.json")
        with tempfile.NamedTemporaryFile("w", dir=report_dir, prefix=".tmp_", suffix=".json", delete=False, encoding="utf-8") as rtf:
            rtf.write(json.dumps(j_obj, indent=2))
            tmp_rep = rtf.name
        os.replace(tmp_rep, rep_path)
        n_err, n_conf, n_fix = _print_lean_summary(src_label, subcmd, j_obj, stream=sys.stderr)
        print(f"[TileCert wrap-{kind}] {src_label}: errors={n_err} conflicts={n_conf} fixes={n_fix} -> {rep_path}", file=sys.stderr)
        return 1 if (strict and (lrc != 0 or n_err > 0)) else 0
    finally:
        if os.path.exists(tmp_out):
            os.unlink(tmp_out)
        if tmp_sass and os.path.exists(tmp_sass):
            os.unlink(tmp_sass)


def _first_positional(argv: List[str]) -> Optional[str]:
    val_flags = {
        "--arch", "--width", "--elem-bytes", "--access-mode", "--tma", "--eval-idx", "--2d", "--kind",
        "--rows", "--cols", "--limit", "--vec", "--per-phase", "--max-phase", "--swizzle", "--mode",
        "--base", "--ptx-expr", "--expr", "--read-expr", "--iv-bound", "--layout", "--compiler", "--std",
        "-I", "--include", "-D", "--define", "--json", "--sarif", "--sf", "--fmt", "--mn", "--k",
        "--batches", "--stride-sfk", "--buf-bytes", "--baseline", "--assume", "--emit-cert",
        "--compile-commands",
    }
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--":
            return argv[i + 1] if i + 1 < len(argv) else None
        if a in val_flags:
            i += 2
            continue
        if a.startswith("-"):
            i += 1
            continue
        return a
    return None


def _has_flag(argv: List[str], flag: str) -> bool:
    pfx = flag + "="
    return any(a == flag or a.startswith(pfx) for a in argv)


def _replace_flag(argv: List[str], old: str, new: str) -> List[str]:
    pfx = old + "="
    out: List[str] = []
    for a in argv:
        if a == old:
            out.append(new)
        elif a.startswith(pfx):
            out.append(new + "=" + a[len(pfx):])
        else:
            out.append(a)
    return out


def _cmd_layout(argv: List[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print("Usage: tilecert layout <flags>")
        print("  tilecert layout --layout \"<expr>\" [--arch sm90|sm100] [--width b32|b64|b128|b256|ldmatrix_x4]")
        print("  tilecert layout --tma <DISABLE|SW32|SW64|SW128|SW128_32B|SW128_64B> --base <bytes> [--arch sm90|sm100|sm120]")
        print("  tilecert layout --2d <fi128|tl-cdna|swizzle> --rows R --cols C [--limit L]")
        print("  tilecert layout --sf <nvfp4|mxfp4|mxfp8> --mn M --k K [--batches L] [--stride-sfk N] [--buf-bytes B]")
        print("  tilecert layout --ptx-expr \"<sexpr>\" [--width <w>] [--iv-bound N]")
        print("  tilecert layout --parametric (--grid-file F.json | --stride-param NAME | --swizzle-grid ... | --preset P) [--emit-cert F]")
        return 0
    if "--parametric" in argv or any(
        _has_flag(argv, f) for f in ("--grid-file", "--stride-param", "--swizzle-grid", "--preset")
    ):
        return _delegate_lean("check-parametric", [a for a in argv if a != "--parametric"])
    if _has_flag(argv, "--layout"):
        return _delegate_lean("check", argv)
    if _has_flag(argv, "--tma"):
        return _delegate_lean("check-tma", _replace_flag(argv, "--tma", "--mode"))
    if _has_flag(argv, "--2d"):
        return _delegate_lean("check-2d", _replace_flag(argv, "--2d", "--kind"))
    if _has_flag(argv, "--sf"):
        return _delegate_lean("check-sf", _replace_flag(argv, "--sf", "--fmt"))
    if _has_flag(argv, "--ptx-expr"):
        return _delegate_lean("check-ptx-expr", _replace_flag(argv, "--ptx-expr", "--expr"))
    target = _first_positional(argv)
    if target is not None:
        print(f"ERROR: to audit GPU kernels, binaries, or headers, use `tilecert audit {target}`", file=sys.stderr)
        return 2
    print("ERROR: `tilecert layout` requires --layout / --tma / --2d / --sf / --ptx-expr / --parametric", file=sys.stderr)
    return 2


def _cmd_optimize(argv: List[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print("Usage: tilecert optimize <flags>")
        print("  tilecert optimize --layout \"<expr>\" [--arch sm90|sm100] [--width <w>] [--out-hpp F] [--out-lean F]")
        print("  tilecert optimize --rows R --cols C --elem-bytes E [--arch sm80|sm90|sm100|cdna3|cdna4|cdna34|gfx942|gfx950] [--width <w>]")
        print("  tilecert optimize --ptx-expr \"<sexpr>\" [--arch sm90|sm100] [--width <w>] [--out-lean F]")
        print("  tilecert optimize --parametric --kind <pad|swizzle|gf2> [--arch sm90|cdna3|cdna4|cdna3And4] [--width b128] [--emit-cert F] [--out-hpp F]")
        return 0
    if "--parametric" in argv or _has_flag(argv, "--kind"):
        return _delegate_lean("optimize-parametric", [a for a in argv if a != "--parametric"])
    if any(_has_flag(argv, f) for f in ("--layout", "--ptx-expr", "--expr", "--rows", "--cols")):
        return _delegate_lean("optimize", _replace_flag(argv, "--ptx-expr", "--expr"))
    print("ERROR: `tilecert optimize` requires --layout, --rows/--cols, --ptx-expr, or --parametric --kind <pad|swizzle|gf2>", file=sys.stderr)
    return 2


def main(argv: Optional[List[str]] = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)

    if argv and argv[0] in ("-V", "--version"):
        print(f"tilecert {__version__}")
        return 0
    if not argv or argv[0] in ("-h", "--help"):
        print(f"TileCert v{__version__}: Lean 4 GPU memory-layout, bank-conflict, and descriptor verifier")
        print("\nUsage: tilecert <command> [options]")
        print("\nCore:")
        print("  audit     <files|dirs...>   Audit kernels, binaries & headers (.cu, .hip, .ptx, .sass, .s, .ttgir, .cubin, .so, .hsaco, .cuh)")
        print("  diff      <before> <after>  Compare two kernels or binaries for bank-conflict, spill, vectorization & perf-lint regressions")
        print("  layout    <flags>           Verify CuTe layouts, TMA/SF descriptors & parametric swizzles")
        print("  optimize  <flags>           Synthesize & prove bank-conflict-free swizzle/padding layouts + C++20 headers")
        print("\nIntegrations:")
        print("  triton    [opts] -- <cmd>   Trace, offline-compile, or audit Triton kernels (.ttgir + lowered PTX/AMDGPU)")
        print("  wrap      <nvcc|hipcc> --   Drop-in compiler interceptor for CMake/Ninja/Make builds")
        print("\nRun `tilecert <command> --help` for options, or `tilecert --version`.")
        return 0

    cmd, rest = argv[0], argv[1:]
    if cmd == "audit":
        return cmd_audit(rest)
    if cmd == "diff":
        return cmd_diff(rest)
    if cmd == "layout":
        return _cmd_layout(rest)
    if cmd == "optimize":
        return _cmd_optimize(rest)
    if cmd == "triton":
        return cmd_audit_triton(rest)
    if cmd == "wrap":
        return _cmd_wrap(rest)

    print(f"ERROR: unknown command '{cmd}' (run `tilecert --help`)", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
