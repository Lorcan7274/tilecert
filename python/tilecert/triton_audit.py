"""Triton kernel tracing, offline compilation, and artifact collection."""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from tilecert.toolchain import _normalize_rocm_arch


def _collect_triton_artifacts(scan_dir: str, include_lowered: bool = True) -> List[str]:
    """Collect `.ttgir` and (by default) lowered `.amdgcn`/`.s`/`.ptx` files from a Triton
    cache/dump directory, deduplicating identical artifacts emitted in both `cache/` and `dump/`."""
    exts = (".ttgir", ".amdgcn", ".s", ".ptx") if include_lowered else (".ttgir",)
    found: List[str] = []
    seen_hashes: set[Tuple[str, str]] = set()
    for root, _, fnames in sorted(os.walk(scan_dir)):
        for fn in sorted(fnames):
            low = fn.lower()
            if not low.endswith(exts):
                continue
            fp = os.path.join(root, fn)
            try:
                digest = hashlib.sha256(Path(fp).read_bytes()).hexdigest()
            except OSError:
                continue
            ext = Path(low).suffix
            key = (ext, digest)
            if key in seen_hashes:
                continue
            seen_hashes.add(key)
            found.append(fp)
    # Order `.ttgir` before lowered assembly for predictable reports
    order = {".ttgir": 0, ".ptx": 1, ".amdgcn": 2, ".s": 3}
    found.sort(key=lambda p: (order.get(Path(p.lower()).suffix, 9), p))
    return found


def _parse_triton_kv(items: List[str], *, parse_literals: bool = False) -> Dict[str, Any]:
    """Parse repeatable `k=v` or comma-separated `k1=v1,k2=v2` CLI options."""
    out: Dict[str, Any] = {}
    for raw in items:
        for part in raw.split(","):
            tok = part.strip()
            if not tok:
                continue
            if "=" not in tok:
                raise ValueError(f"expected key=value pair, got '{tok}'")
            k, v = tok.split("=", 1)
            k, v = k.strip(), v.strip()
            if parse_literals:
                try:
                    out[k] = ast.literal_eval(v)
                except (ValueError, SyntaxError):
                    out[k] = v
            else:
                out[k] = v
    return out


def _resolve_triton_target_spec(arch: str, warp_size: Optional[int] = None) -> Tuple[str, Any, int]:
    """Map a TileCert `--arch` string to Triton `GPUTarget(backend, arch, warp_size)` arguments."""
    a = (arch or "sm_90a").strip().lower()
    if a in ("auto", "sm_90a", "sm_90", "sm90", "hopper", "h100"):
        return ("cuda", 90, warp_size or 32)
    if a in ("sm_100a", "sm_100", "sm100", "sm_101", "sm_101a", "sm_103a", "sm_103", "sm_107a", "sm_107", "sm_110a", "sm_110", "sm110", "thor", "blackwell", "b200", "b300"):
        return ("cuda", 100, warp_size or 32)
    if a in ("sm_120", "sm120", "sm_120a"):
        return ("cuda", 120, warp_size or 32)
    if a in ("sm_80", "sm80", "ampere", "a100"):
        return ("cuda", 80, warp_size or 32)
    if a in ("sm_89", "sm89", "ada"):
        return ("cuda", 89, warp_size or 32)
    norm_amd = _normalize_rocm_arch(a)
    if norm_amd.startswith("gfx"):
        return ("hip", norm_amd, warp_size or 64)
    m = re.match(r"^sm_?(\d+)", a)
    if m:
        return ("cuda", int(m.group(1)), warp_size or 32)
    raise ValueError(f"unsupported Triton offline target arch '{arch}'")


def _default_divisible_indices(
    arg_names: List[str],
    signature: Dict[str, str],
    explicit: Optional[List[str]] = None,
) -> Tuple[int, ...]:
    """Compute parameter indices that should receive `tt.divisibility=16` during offline
    Triton compilation (matching Triton JIT hints so AMD buffer ops avoid
    `unrealized_conversion_cast` failures)."""
    if explicit is not None:
        wanted = {x.strip() for x in explicit if x.strip()}
        return tuple(i for i, nm in enumerate(arg_names) if nm in wanted)
    idxs: List[int] = []
    for i, nm in enumerate(arg_names):
        ty = signature.get(nm, "")
        if not ty:
            continue
        low = nm.lower()
        if ty.startswith("*") or "stride" in low or low.startswith("ld"):
            idxs.append(i)
    return tuple(idxs)


def _compile_triton_offline(
    *,
    py_file: str,
    kernel_name: str,
    signature: Dict[str, str],
    constexprs: Dict[str, Any],
    arch: str,
    out_dir: str,
    num_warps: int = 4,
    num_stages: int = 2,
    warp_size: Optional[int] = None,
    divisibility_hints: bool = True,
    divisible_args: Optional[List[str]] = None,
) -> List[str]:
    """Compile a `@triton.jit` / `@gluon.jit` kernel offline (no GPU required) via
    `triton.compile(ASTSource(...), target=GPUTarget(...))` and dump `.ttgir` + lowered
    `.ptx`/`.amdgcn` into `out_dir`."""
    try:
        import triton
        from triton.backends.compiler import GPUTarget
        from triton.compiler import ASTSource
    except ImportError as exc:
        raise RuntimeError(
            f"offline Triton compilation requires `triton` to be installed in this Python environment ({exc})"
        ) from exc

    mod_path = Path(py_file).resolve()
    if not mod_path.is_file():
        raise FileNotFoundError(f"Triton kernel source file not found: {py_file}")
    backend, arch_val, ws = _resolve_triton_target_spec(arch, warp_size=warp_size)

    # Install lightweight GPU-less torch.cuda mocks when running on a CPU-only machine so
    # kernel modules that query device properties at import time load cleanly.
    torch_orig: Dict[str, Any] = {}
    try:
        import torch  # type: ignore[import-not-found]
        if not torch.cuda.is_available():
            is_hip = backend == "hip"
            cap = (9, 0) if not is_hip else (9, 5 if "950" in str(arch_val) else 4)
            if not is_hip and isinstance(arch_val, int):
                cap = (arch_val // 10, arch_val % 10)

            class _OfflineDevProps:
                major, minor = cap
                multi_processor_count = 132
                total_memory = 80 * 1024**3
                warp_size = 64 if is_hip else 32
                name = "AMD Instinct MI350X" if is_hip else "NVIDIA H100 80GB HBM3"
                gcnArchName = str(arch_val) if is_hip else ""

            for attr, fn_mock in (
                ("is_available", lambda: True),
                ("device_count", lambda: 1),
                ("current_device", lambda: 0),
                ("get_device_capability", lambda device=None: cap),
                ("get_device_properties", lambda device=None: _OfflineDevProps()),
            ):
                if hasattr(torch.cuda, attr):
                    torch_orig[attr] = getattr(torch.cuda, attr)
                    setattr(torch.cuda, attr, fn_mock)
    except Exception:
        pass

    parent_dir = str(mod_path.parent)
    added_path = parent_dir not in sys.path
    if added_path:
        sys.path.insert(0, parent_dir)
    try:
        spec = importlib.util.spec_from_file_location(f"_tilecert_triton_{mod_path.stem}", str(mod_path))
        if spec is None or spec.loader is None:
            raise RuntimeError(f"could not load Python module from {py_file}")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
    finally:
        if added_path and parent_dir in sys.path:
            sys.path.remove(parent_dir)
        if torch_orig:
            try:
                import torch  # type: ignore[import-not-found]
                for attr, orig in torch_orig.items():
                    setattr(torch.cuda, attr, orig)
            except Exception:
                pass

    fn = getattr(mod, kernel_name, None)
    if fn is None:
        raise AttributeError(f"kernel '{kernel_name}' not found in {py_file}")

    arg_names: List[str] = list(getattr(fn, "arg_names", list(signature.keys())))
    target = GPUTarget(backend, arch_val, ws)

    attrs: Any = None
    if divisibility_hints:
        div16 = _default_divisible_indices(arg_names, signature, explicit=divisible_args)
        if div16:
            try:
                from triton.backends.compiler import AttrsDescriptor

                attrs = AttrsDescriptor(divisible_by_16=div16)
            except Exception:
                attrs = {(i,): [["tt.divisibility", 16]] for i in div16}

    src_kwargs: Dict[str, Any] = {"fn": fn, "signature": signature, "constexprs": constexprs}
    if attrs is not None:
        src_kwargs["attrs"] = attrs
    try:
        src = ASTSource(**src_kwargs)
    except TypeError:
        # Older Triton versions use `constants` instead of `constexprs`
        src_kwargs.pop("constexprs", None)
        src_kwargs["constants"] = constexprs
        src = ASTSource(**src_kwargs)

    options = {"num_warps": num_warps, "num_stages": num_stages}
    compiled = triton.compile(src, target=target, options=options)

    emitted: List[str] = []
    asm_map = getattr(compiled, "asm", {}) or {}
    safe_name = re.sub(r"[^A-Za-z0-9_]+", "_", kernel_name)
    for key, ext in (("ttgir", ".ttgir"), ("ptx", ".ptx"), ("amdgcn", ".amdgcn")):
        content = asm_map.get(key)
        if content:
            out_path = os.path.join(out_dir, f"{safe_name}{ext}")
            if isinstance(content, bytes):
                Path(out_path).write_bytes(content)
            else:
                Path(out_path).write_text(str(content), encoding="utf-8")
            emitted.append(out_path)
    return emitted


def cmd_audit_triton(argv: List[str]) -> int:
    cmd_args: List[str] = []
    if "--" in argv:
        sep = argv.index("--")
        opt_argv, cmd_args = argv[:sep], argv[sep + 1 :]
    else:
        opt_argv = argv

    p = argparse.ArgumentParser(
        prog="tilecert triton",
        description="Trace, offline-compile, or audit Triton kernels (.ttgir + lowered PTX/AMDGPU).",
        epilog="Example: tilecert triton -- python my_triton_kernel.py",
    )
    g_src = p.add_argument_group("Input / Compilation")
    g_src.add_argument("--dir", default=None, help="Directory of pre-dumped Triton .ttgir/.amdgcn/.ptx artifacts")
    g_src.add_argument("--offline", action="store_true", help="Compile a Triton/Gluon kernel offline without a GPU")
    g_src.add_argument("--file", default=None, help="Python file containing the @triton.jit/@gluon.jit kernel (--offline)")
    g_src.add_argument("--kernel", default=None, help="Kernel function name (or file.py:kernel_name) (--offline)")
    g_src.add_argument("--sig", action="append", default=[], help="Signature pairs k=ty (e.g. x_ptr=*bf16,stride=i32)")
    g_src.add_argument("--constexpr", action="append", default=[], help="Constexpr pairs k=val (e.g. BLOCK_M=64)")
    g_src.add_argument("--num-warps", type=int, default=4, help="Triton num_warps for --offline (default: 4)")
    g_src.add_argument("--num-stages", type=int, default=2, help="Triton num_stages for --offline (default: 2)")
    g_src.add_argument("--warp-size", type=int, default=None, help="Override Triton GPUTarget warp_size")
    g_src.add_argument("--divisible-by-16", default=None, help="Comma-separated arg names for tt.divisibility=16 hints")
    g_src.add_argument("--no-divisibility-hints", action="store_true", help="Disable automatic tt.divisibility=16 hints")
    g_src.add_argument("--dump-dir", default=None, help="Optional directory to keep compiled offline artifacts")
    g_src.add_argument("--ttgir-only", action="store_true", help="Audit only .ttgir (skip lowered .amdgcn/.ptx)")

    g_ana = p.add_argument_group("Analysis & Output")
    g_ana.add_argument("--arch", default="auto", help="Target arch (auto, sm_90a, sm_100a, gfx942, gfx950)")
    g_ana.add_argument("--suggest-fix", dest="suggest_fix", action="store_true", default=True, help="Synthesize verified fixes (default: on)")
    g_ana.add_argument("--no-suggest-fix", dest="suggest_fix", action="store_false", help="Disable fix synthesis")
    g_ana.add_argument("--strict", action="store_true", help="Fail on unverified/opaque memory sites")
    g_ana.add_argument("--hot-only", action="store_true", help="Report only loop-hot bank conflicts")
    g_ana.add_argument("--user-only", action="store_true", help="Omit compiler-lowered conflicts from counts and reports")
    g_ana.add_argument("--emit-cert", default=None, help="Output .lean certificate file or directory")
    g_ana.add_argument("--json", default=None, help="Write JSON audit report to path")
    g_ana.add_argument("--sarif", default=None, help="Write SARIF 2.1.0 report to path")
    g_ana.add_argument("--fail-on-conflict", action="store_true", help="Exit 1 on bank conflicts in addition to hard errors")
    args = p.parse_args(opt_argv)

    if not args.offline and not args.dir and not cmd_args:
        print("ERROR: provide `--dir <triton_dir>`, `--offline --file F --kernel K --sig ...`, or `-- <command...>`", file=sys.stderr)
        return 2

    with tempfile.TemporaryDirectory(prefix="tilecert_triton_") as tmpdir:
        artifacts: List[str] = []
        if args.offline:
            py_file = args.file
            kname = args.kernel
            if not py_file and kname and ":" in kname:
                py_file, kname = kname.rsplit(":", 1)
            if not py_file or not kname:
                print("ERROR: `--offline` requires `--file <kernel.py> --kernel <fn_name>` (or `--kernel file.py:fn`)", file=sys.stderr)
                return 2
            try:
                sig = _parse_triton_kv(args.sig, parse_literals=False)
                cexpr = _parse_triton_kv(args.constexpr, parse_literals=True)
                div_list = [x.strip() for x in args.divisible_by_16.split(",") if x.strip()] if args.divisible_by_16 else None
                out_dir = args.dump_dir or tmpdir
                os.makedirs(out_dir, exist_ok=True)
                eff_arch = "sm_90a" if args.arch == "auto" else args.arch
                artifacts = _compile_triton_offline(
                    py_file=py_file,
                    kernel_name=kname,
                    signature=sig,
                    constexprs=cexpr,
                    arch=eff_arch,
                    out_dir=out_dir,
                    num_warps=args.num_warps,
                    num_stages=args.num_stages,
                    warp_size=args.warp_size,
                    divisibility_hints=not args.no_divisibility_hints,
                    divisible_args=div_list,
                )
            except Exception as exc:
                print(f"ERROR: offline Triton compilation failed: {exc}", file=sys.stderr)
                return 2
            if args.ttgir_only:
                artifacts = [a for a in artifacts if a.lower().endswith(".ttgir")]
        else:
            scan_dir = args.dir
            if scan_dir:
                if not os.path.isdir(scan_dir):
                    print(f"ERROR: Triton artifact directory not found: {scan_dir}", file=sys.stderr)
                    return 2
            else:
                cache_dir, dump_dir = os.path.join(tmpdir, "cache"), os.path.join(tmpdir, "dump")
                os.makedirs(cache_dir, exist_ok=True)
                os.makedirs(dump_dir, exist_ok=True)
                env = dict(os.environ, TRITON_CACHE_DIR=cache_dir, TRITON_ALWAYS_COMPILE="1", TRITON_KERNEL_DUMP="1", TRITON_DUMP_DIR=dump_dir)
                print(f"[TileCert triton] running: {' '.join(cmd_args)}", file=sys.stderr)
                try:
                    res = subprocess.run(cmd_args, env=env)
                except OSError as exc:
                    print(f"ERROR: failed to execute command '{cmd_args[0]}': {exc}", file=sys.stderr)
                    return 2
                if res.returncode != 0:
                    return res.returncode
                scan_dir = tmpdir
            artifacts = _collect_triton_artifacts(scan_dir, include_lowered=not args.ttgir_only)

        if not artifacts:
            print("[TileCert triton] WARNING: no .ttgir/.amdgcn/.ptx artifacts found", file=sys.stderr)
            return 0
        fwd = list(artifacts)
        if args.arch != "auto":
            fwd += ["--arch", args.arch]
        if not args.suggest_fix:
            fwd.append("--no-suggest-fix")
        if args.strict:
            fwd.append("--strict")
        if args.hot_only:
            fwd.append("--hot-only")
        if args.user_only:
            fwd.append("--user-only")
        if args.emit_cert:
            fwd += ["--emit-cert", args.emit_cert]
        if args.json:
            fwd += ["--json", args.json]
        if args.sarif:
            fwd += ["--sarif", args.sarif]
        if args.fail_on_conflict:
            fwd.append("--fail-on-conflict")
        from tilecert.cli import cmd_audit

        return cmd_audit(fwd, prog="tilecert triton")
