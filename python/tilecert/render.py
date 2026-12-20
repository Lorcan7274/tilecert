"""Audit output formatting, provenance annotation, and SARIF 2.1.0 merging."""

from __future__ import annotations

import json
import os
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from tilecert import __version__


def _normalize_uri(uri: str, base_dir: str, fallback_source: str) -> str:
    if not uri or uri in ("<stdin>", "<unknown>"):
        uri = fallback_source
    if ("tilecert_audit_" in uri or "tilecert_action_" in uri) and fallback_source:
        uri = fallback_source
    try:
        rel = os.path.relpath(os.path.abspath(uri), os.path.abspath(base_dir))
        if not rel.startswith(".."):
            return rel.replace(os.sep, "/")
    except Exception:
        pass
    return uri.replace(os.sep, "/")


def merge_sarif_docs(docs: List[Tuple[Dict[str, Any], str]], base_dir: str) -> Dict[str, Any]:
    from tilecert.baseline import _RULES

    known_rules: Dict[str, Dict[str, Any]] = {
        rid: {"id": rid, "shortDescription": {"text": desc}, "defaultConfiguration": {"level": level}}
        for rid, level, desc in _RULES.values()
    }
    rules_by_id: Dict[str, Dict[str, Any]] = {}
    all_results: List[Dict[str, Any]] = []
    for doc, fallback_src in docs:
        for run in doc.get("runs", []):
            driver = (run.get("tool") or {}).get("driver") or {}
            for rule in driver.get("rules") or []:
                rid = rule.get("id")
                if rid and rid not in rules_by_id:
                    rules_by_id[rid] = rule
            for res in run.get("results") or []:
                rc = json.loads(json.dumps(res))
                rid = rc.get("ruleId")
                if rid and rid not in rules_by_id:
                    rules_by_id[rid] = known_rules.get(
                        rid,
                        {"id": rid, "shortDescription": {"text": rid}},
                    )
                for loc in rc.get("locations") or []:
                    al = (loc.get("physicalLocation") or {}).get("artifactLocation")
                    if isinstance(al, dict) and "uri" in al:
                        al["uri"] = _normalize_uri(str(al["uri"]), base_dir, fallback_src)
                all_results.append(rc)
    return {
        "version": "2.1.0",
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "TileCert",
                    "version": __version__,
                    "informationUri": "https://github.com/djsaunde/tilecert",
                    "rules": list(rules_by_id.values()),
                }
            },
            "results": all_results,
        }],
    }


def _is_parametric_always_conflict(ps: Dict[str, Any]) -> bool:
    return (
        ps.get("verdict") == "ALWAYS_CONFLICT"
        and bool(ps.get("periodicity_proved", True))
        and ps.get("kind") != "atomic"
    )


_TRITON_REDUCE_TOKENS = ("tl.sum(", "tl.max(", "tl.min(", "tl.reduce(", "tl.cumsum(", "tl.associative_scan(")
_TRITON_LAYOUT_TOKENS = ("tl.trans(", "tl.dot(", "tl.reshape(", "tl.view(", "tl.permute(")
_TRITON_KERNEL_PREFIXES = (
    "triton_poi_",
    "triton_red_",
    "triton_per_",
    "triton_tem_",
    "triton_unk_",
    "_triton_",
    "__triton_",
)
_CDNA4_NARROW_LDS_RE = re.compile(
    r"^ds_(?:read|write)(?:2(?:st64)?)?_(?:b32|u16|i16|b16|u8|i8|b8)(?:_d16(?:_hi)?)?$"
)
_TRITON_DWARF_PY_RE = re.compile(r'\.file\s+\d+[^\n"]*?"[^"\n]+\.py"')
_TRITON_META_RE = re.compile(r"(?:triton_(?:poi|red|per|tem|unk)_|triton/language/|triton_version)", re.I)


def _read_py_source_cached(path: str, cache: Dict[str, Optional[List[str]]]) -> Optional[List[str]]:
    if path in cache:
        return cache[path]
    try:
        if os.path.isfile(path):
            lines = Path(path).read_text(encoding="utf-8", errors="replace").splitlines()
            cache[path] = lines
            return lines
    except OSError:
        pass
    cache[path] = None
    return None


def _detect_triton_artifact_provenance(
    source_path: str,
    artifact_path: str,
    prog: str = "tilecert audit",
) -> Optional[str]:
    """Detect whether an audited compiled artifact (.cubin/.hsaco/.ptx/.s/.amdgcn) originated
    from Triton / TorchInductor lowering, even when DWARF line info is stripped.
    """
    low_src = source_path.lower()
    if low_src.endswith((".cu", ".cuh", ".hip", ".cpp", ".cc", ".cxx", ".h", ".hpp")):
        return None
    if prog == "tilecert triton":
        return "triton-binary-lowering"
    try:
        sp = Path(source_path)
        parent = sp.parent
        stem = sp.stem
        # Sibling Triton cache/dump artifacts (.ttgir/.ttir or Triton metadata JSON)
        if any((parent / f"{stem}{ext}").is_file() for ext in (".ttgir", ".ttir")):
            return "triton-binary-lowering"
        meta_json = parent / f"{stem}.json"
        if meta_json.is_file():
            try:
                with open(meta_json, "rb") as mfh:
                    meta_head = mfh.read(8192).decode("utf-8", errors="replace")
                meta = json.loads(meta_head)
                if isinstance(meta, dict) and (
                    "triton_version" in meta
                    or ("num_warps" in meta and "num_stages" in meta and "hash" in meta)
                ):
                    return "triton-binary-lowering"
            except (OSError, json.JSONDecodeError):
                pass
    except OSError:
        pass
    try:
        if artifact_path and os.path.isfile(artifact_path):
            with open(artifact_path, "rb") as afh:
                head = afh.read(65536).decode("utf-8", errors="replace")
            if _TRITON_DWARF_PY_RE.search(head) or _TRITON_META_RE.search(head):
                return "triton-binary-lowering"
    except OSError:
        pass
    return None


def _is_cdna4_narrow_2way_conflict(arch: str, site: Dict[str, Any]) -> bool:
    """True when a site matches the CDNA4 (gfx950) 64-vs-32-bank <=32-bit LDS lowering bug."""
    arch_l = (arch or "").lower()
    if arch_l not in ("cdna4", "gfx950"):
        return False
    op = str(site.get("opcode") or "").lower()
    mw = site.get("max_way")
    return mw == 2 and bool(_CDNA4_NARROW_LDS_RE.match(op))


def _classify_site_ownership(
    subcmd: str,
    site: Dict[str, Any],
    py_cache: Dict[str, Optional[List[str]]],
    *,
    kernel_name: str = "",
    arch: str = "",
    artifact_provenance: Optional[str] = None,
) -> Tuple[str, Optional[str]]:
    """Classify a bank-conflict site as `user-layout` vs `compiler-lowered`.

    CUDA/HIP/C++ shared-memory layouts are owned by the kernel author (`user-layout`).
    Conflicts attributed to `.ttgir` shared allocs, `.py` DWARF debug info, TorchInductor
    kernel prefixes, or Triton binary/cache artifacts come from compiler-synthesized
    shared/LDS layouts where the user cannot directly pad or swizzle the scratch buffer
    (`compiler-lowered`). On CDNA4 (`gfx950`), 2-way `<=32-bit` Triton LDS conflicts are
    further tagged `cdna4-32bank` to flag Triton's 64-vs-32 effective bank lowering mismatch.
    """
    if subcmd == "audit-ttgir":
        return ("compiler-lowered", "triton-ttgir-alloc")

    own: str = "user-layout"
    reason: Optional[str] = None

    sf = site.get("source_file")
    k_low = (kernel_name or "").lower()
    if isinstance(sf, str) and sf.lower().endswith(".py"):
        own = "compiler-lowered"
        reason = "triton-dsl-lowering"
        lines = _read_py_source_cached(sf, py_cache)
        sl = site.get("source_line")
        if lines is not None:
            if isinstance(sl, int) and 1 <= sl <= len(lines):
                src_line = lines[sl - 1]
                if any(tok in src_line for tok in _TRITON_REDUCE_TOKENS):
                    reason = "triton-reduce-lowering"
                elif any(tok in src_line for tok in _TRITON_LAYOUT_TOKENS):
                    reason = "triton-layout-lowering"
            if any("@triton.autotune" in ln or "triton.autotune(" in ln for ln in lines):
                reason = f"{reason}+autotuned"
    elif any(k_low.startswith(pfx) for pfx in _TRITON_KERNEL_PREFIXES):
        own = "compiler-lowered"
        reason = "torchinductor-triton-lowering"
    elif artifact_provenance:
        own = "compiler-lowered"
        reason = artifact_provenance

    if own == "compiler-lowered" and _is_cdna4_narrow_2way_conflict(arch, site):
        reason = "triton-cdna4-32bank-lowering" if reason in (None, "triton-binary-lowering") else f"{reason}+cdna4-32bank"

    return (own, reason)


def _annotate_ownership(
    subcmd: str,
    json_obj: Dict[str, Any],
    *,
    artifact_provenance: Optional[str] = None,
    sarif_obj: Optional[Dict[str, Any]] = None,
) -> None:
    """Stamp `ownership` (`user-layout` | `compiler-lowered`) onto conflicting sites and counts."""
    py_cache: Dict[str, Optional[List[str]]] = {}
    if subcmd == "audit-ttgir":
        sites = json_obj.get("shared_allocs") or json_obj.get("sites") or []
        u_cnt = c_cnt = 0
        for s in sites:
            if isinstance(s, dict) and not s.get("bank_conflict_free", s.get("bcf", True)):
                own, reason = _classify_site_ownership(subcmd, s, py_cache)
                s["ownership"] = own
                if reason:
                    s["ownership_reason"] = reason
                if own == "compiler-lowered":
                    c_cnt += 1
                else:
                    u_cnt += 1
        json_obj["user_layout_conflicts"] = u_cnt
        json_obj["compiler_lowered_conflicts"] = c_cnt
        return

    site_own_by_kpc: Dict[Tuple[str, int], Tuple[str, Optional[str]]] = {}
    for k in json_obj.get("kernels") or []:
        if not isinstance(k, dict):
            continue
        kname = str(k.get("name") or "")
        karch = str(k.get("arch") or "")
        sites = (
            k.get("smem_site_reports") or k.get("sites") or []
            if subcmd in ("audit-ptx", "audit-sass")
            else k.get("lds_site_reports") or []
        )
        u_cnt = c_cnt = 0
        for s in sites:
            if isinstance(s, dict) and not s.get("bank_conflict_free", True) and s.get("impact_tier") != "likely-ptxas-fused":
                own, reason = _classify_site_ownership(
                    subcmd,
                    s,
                    py_cache,
                    kernel_name=kname,
                    arch=karch,
                    artifact_provenance=artifact_provenance,
                )
                s["ownership"] = own
                if reason:
                    s["ownership_reason"] = reason
                pc = s.get("pc")
                if isinstance(pc, int):
                    site_own_by_kpc[(kname, pc)] = (own, reason)
                if own == "compiler-lowered":
                    c_cnt += 1
                else:
                    u_cnt += 1
        k["user_layout_conflicts"] = u_cnt
        k["compiler_lowered_conflicts"] = c_cnt

    if isinstance(sarif_obj, dict) and site_own_by_kpc:
        for run in sarif_obj.get("runs") or []:
            if not isinstance(run, dict):
                continue
            for res in run.get("results") or []:
                if not isinstance(res, dict):
                    continue
                props = res.setdefault("properties", {})
                kname = str(props.get("kernel") or "")
                pc = props.get("pc")
                if isinstance(pc, int) and (kname, pc) in site_own_by_kpc:
                    own, reason = site_own_by_kpc[(kname, pc)]
                    props["ownership"] = own
                    if reason:
                        props["ownership_reason"] = reason


def _print_lean_summary(
    source: str,
    subcmd: str,
    json_obj: Dict[str, Any],
    stream: Any = None,
    check_global: bool = False,
    user_only: bool = False,
) -> Tuple[int, int, int]:
    if stream is None:
        stream = sys.stdout
    n_err = 0
    n_conf = 0
    fixes = json_obj.get("suggested_fixes") or []
    fix_by_kpc: Dict[Tuple[str, int], str] = {
        (f.get("kernel", ""), int(f.get("pc", -1))): str(f.get("fix", ""))
        for f in fixes
    }
    if subcmd == "audit-ttgir":
        sites = json_obj.get("shared_allocs") or json_obj.get("sites") or []
        errs = json_obj.get("errors") or []
        n_err += len(errs)
        u_conf = c_conf = 0
        for s in sites:
            if not s.get("bank_conflict_free", s.get("bcf", True)):
                if s.get("ownership") == "compiler-lowered":
                    c_conf += 1
                else:
                    u_conf += 1
        n_conf += u_conf if user_only else (u_conf + c_conf)
        tag = "FAIL" if n_err > 0 else ("WARN" if n_conf > 0 else "PASS")
        arch = json_obj.get("arch", "ttgir")
        own_sfx = f" (user={u_conf}, compiler_lowered={c_conf})" if c_conf > 0 else ""
        print(f"[{tag}] {source} (ttgir/{arch}): shared_allocs={len(sites)} conflicts={n_conf}{own_sfx} errors={n_err}", file=stream)
        grouped_ttg: Dict[Tuple[str, str, Optional[str], Optional[str]], Dict[str, Any]] = {}
        n_fix = 0
        for s in sites:
            if not s.get("bank_conflict_free", s.get("bcf", True)):
                if user_only and s.get("ownership") == "compiler-lowered":
                    continue
                kn = str(s.get("kernel", ""))
                ln = int(s.get("line", -1))
                enc = str(s.get("encoding_name", s.get("name", "site")))
                fx = s.get("suggested_fix") or fix_by_kpc.get((kn, ln))
                own_lbl = (
                    f"compiler-lowered: {s['ownership_reason']}"
                    if s.get("ownership") == "compiler-lowered" and s.get("ownership_reason")
                    else ("compiler-lowered" if s.get("ownership") == "compiler-lowered" else None)
                )
                if fx:
                    n_fix += 1
                gkey = (kn, enc, fx, own_lbl)
                entry = grouped_ttg.get(gkey)
                stall = s.get("stall_metric", s.get("max_way", "?"))
                if entry is None:
                    grouped_ttg[gkey] = {"count": 1, "line": ln, "stall": stall, "shape": s.get("shape_per_cta")}
                else:
                    entry["count"] += 1
        for (kn, enc, fx, own_lbl), info in grouped_ttg.items():
            cnt = info["count"]
            cnt_s = f" (x{cnt} allocs)" if cnt > 1 else ""
            loc_s = f" line {info['line']}" if info["line"] >= 0 else ""
            own_s = f" [{own_lbl}]" if own_lbl else ""
            print(
                f"  CONFLICT {kn}{loc_s} {enc}{cnt_s} stall={info['stall']}{own_s}"
                + (f" -> FIX: {fx}" if fx else ""),
                file=stream,
            )
        for w in json_obj.get("warnings") or []:
            if isinstance(w, str) and w.startswith(("INT32-OFFSET-OVERFLOW", "SHIFT-UB", "DIV-BY-ZERO")):
                print(f"  WARN [LINT]: {w}", file=stream)
        for e in errs:
            print(f"  ERROR: {e}", file=stream)
        return n_err, n_conf, n_fix

    for k in json_obj.get("kernels") or []:
        kname = k.get("name", "<kernel>")
        arch = k.get("arch", "")
        k_errs = k.get("errors") or []
        unmodeled = 0
        if subcmd in ("audit-ptx", "audit-sass"):
            sites = k.get("smem_site_reports") or k.get("sites") or []
            kc = int(k.get("smem_sites_bank_conflicts", k.get("conflict_sites", 0)))
            tot_s = int(k.get("smem_sites_sliced", len(sites)))
            tot_all = int(k.get("smem_sites_total", tot_s))
        else:
            sites = k.get("lds_site_reports") or []
            kc = int(k.get("lds_sites_bank_conflicts", 0))
            tot_s = int(k.get("lds_sites_sliced", len(sites)))
            tot_all = int(k.get("lds_sites_total", tot_s))
            unmodeled = int(k.get("unmodeled_lds_ops", 0))
        psites = k.get("parametric_sites") or []
        param_always_conf = sum(1 for ps in psites if _is_parametric_always_conflict(ps))
        c_conf = int(k.get("compiler_lowered_conflicts", 0))
        u_conf = int(k.get("user_layout_conflicts", max(0, kc - c_conf)))
        if user_only and c_conf > 0:
            kc = max(0, kc - c_conf)
        kc += param_always_conf
        n_err += len(k_errs)
        n_conf += kc
        if k_errs:
            tag = "FAIL"
        elif kc > 0:
            tag = "WARN"
        elif (tot_all > 0 or unmodeled > 0) and tot_s == 0 and not psites:
            tag = "UNVERIFIED"
        elif tot_s + len(psites) < tot_all:
            tag = "PARTIAL"
        elif psites:
            tag = "PARAM"
        else:
            tag = "PASS"
        param_sfx = f" param={len(psites)}" if psites else ""
        own_sfx = f" (user={u_conf + param_always_conf}, compiler_lowered={c_conf})" if c_conf > 0 else ""
        print(f"[{tag}] {source} :: {kname} ({arch}) sites={tot_s}/{tot_all}{param_sfx} conflicts={kc}{own_sfx} errors={len(k_errs)}", file=stream)
        sass = k.get("sass_smem_ops")
        if isinstance(sass, dict) and sass.get("total", 0) > 0:
            extra_m = ""
            if sass.get("ldsm", 0) or sass.get("stsm", 0):
                extra_m = f" LDSM={sass.get('ldsm', 0)} STSM={sass.get('stsm', 0)}"
            print(
                f"  SASS SMEM: LDS.32={sass.get('lds_32', 0)} LDS.64={sass.get('lds_64', 0)} LDS.128={sass.get('lds_128', 0)} "
                f"STS.32={sass.get('sts_32', 0)} STS.64={sass.get('sts_64', 0)} STS.128={sass.get('sts_128', 0)}{extra_m}",
                file=stream,
            )
        # Group repeated conflict/fix lines by (source_file, source_line, fix, op, ownership)
        grouped: Dict[Tuple[Optional[str], Optional[int], Optional[str], Optional[str], Optional[str]], Dict[str, Any]] = {}
        for s in sites:
            if not s.get("bank_conflict_free", True) and s.get("impact_tier") != "likely-ptxas-fused":
                if user_only and s.get("ownership") == "compiler-lowered":
                    continue
                pc = int(s.get("pc", -1))
                op = str(s.get("opcode", "mem"))
                mw = s.get("max_way", "?")
                sf, sl = s.get("source_file"), s.get("source_line")
                fx = fix_by_kpc.get((kname, pc))
                own_lbl = (
                    f"compiler-lowered: {s['ownership_reason']}"
                    if s.get("ownership") == "compiler-lowered" and s.get("ownership_reason")
                    else ("compiler-lowered" if s.get("ownership") == "compiler-lowered" else None)
                )
                gkey = (sf, sl, fx, None if fx else op, own_lbl)
                entry = grouped.get(gkey)
                if entry is None:
                    grouped[gkey] = {"count": 1, "first_pc": pc, "first_op": op, "max_way": mw}
                else:
                    entry["count"] += 1
                    if isinstance(mw, int) and isinstance(entry["max_way"], int):
                        entry["max_way"] = max(entry["max_way"], mw)
        for (sf, sl, fx, _, own_lbl), info in grouped.items():
            loc = f" ({os.path.basename(sf)}:{sl})" if sf and sl else (f" (line {sl})" if sl else "")
            own_s = f" [{own_lbl}]" if own_lbl else ""
            cnt = info["count"]
            if cnt == 1:
                print(
                    f"  CONFLICT [PROVED] pc={info['first_pc']} {info['first_op']}{loc} maxWay={info['max_way']}{own_s}"
                    + (f" -> FIX: {fx}" if fx else ""),
                    file=stream,
                )
            else:
                print(
                    f"  CONFLICT [PROVED]{loc} (x{cnt} sites, e.g. pc={info['first_pc']} {info['first_op']}, maxWay={info['max_way']}){own_s}"
                    + (f" -> FIX: {fx}" if fx else ""),
                    file=stream,
                )
        for ps in k.get("parametric_sites") or []:
            p_lbl = ps.get("param_name", "param")
            if ps.get("param2_name"):
                p_lbl = f"{p_lbl},{ps['param2_name']}"
            wit = ps.get("worst_witness")
            wit_s = f" (worst={ps.get('worst_way', 1)}-way @ {ps.get('param_name', 'p')}={wit})" if wit is not None else ""
            pm = ps.get("proof_method")
            pm_s = f" [proof={pm}]" if pm else ""
            print(
                f"  PARAM pc={ps.get('pc')} {ps.get('opcode')} param={p_lbl} "
                f"verdict={ps.get('verdict')}{pm_s} precondition: {ps.get('precondition')}{wit_s}",
                file=stream,
            )
        if check_global:
            for g in k.get("global_site_reports") or k.get("global_sites") or []:
                if not g.get("coalesced", True):
                    if "distinct_sectors_32b" in g or "distinct_sectors" in g:
                        ds = g.get("distinct_sectors_32b", g.get("distinct_sectors"))
                        ids = g.get("ideal_sectors_32b", g.get("ideal_sectors"))
                        print(
                            f"  [GLOBAL] pc={g.get('pc')} {g.get('opcode')}: "
                            f"{ds} 32B sectors (ideal {ids})",
                            file=stream,
                        )
                    else:
                        print(
                            f"  [GLOBAL] pc={g.get('pc')} {g.get('opcode')}: "
                            f"{g.get('distinct_cache_lines_64b')} cache lines (ideal {g.get('ideal_cache_lines_64b')})",
                            file=stream,
                        )
        for w in k.get("warnings") or []:
            if isinstance(w, str) and w.startswith((
                "PATTERN-09", "GLOBAL-DEVEC", "NUMERIC-SLOWPATH",
                "ACCIDENTAL-FP64", "HOT-INT-DIV", "FP16-DEVEC",
                "INT32-OFFSET-OVERFLOW", "SHIFT-UB", "DIV-BY-ZERO",
            )):
                print(f"  WARN [LINT]: {w}", file=stream)
        for e in k_errs:
            tag = "STATIC" if "Uninitialized" in str(e) else "PROVED"
            print(f"  ERROR [{tag}]: {e}", file=stream)
    return n_err, n_conf, len(fixes)
