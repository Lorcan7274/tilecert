"""Before/after regression comparison (`tilecert diff`) across PTX, AMDGPU, SASS, and TTGIR."""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from tilecert.binaries import (
    AMD_BIN_EXTS,
    NVIDIA_BIN_EXTS,
    _extract_sass_smem_ops,
    _unpack_binary,
)
from tilecert.lean_runner import _find_lean_cli, _lean_cli_missing_msg, _run_lean_audit, available_cpus
from tilecert.render import _is_parametric_always_conflict
from tilecert.toolchain import (
    _detect_ptx_arch,
    _read_head,
    compile_cu_to_ptx,
    compile_hip_to_asm,
)


def _is_store_opcode(op: str) -> bool:
    o = (op or "").lower()
    return (
        o.startswith("st.")
        or o == "sts"
        or o.startswith("sts.")
        or o.startswith("stsm")
        or o.startswith("ldgsts")
        or o.startswith("atoms")
        or o.startswith("reds")
        or o.startswith("ds_write")
        or o.startswith("ds_store")
        or o.startswith("atom.")
        or o.startswith("red.")
        or "stmatrix" in o
    )


def _first_present_int(d: Dict[str, Any], keys: Tuple[str, ...], default: int) -> int:
    for k in keys:
        v = d.get(k)
        if v is not None and not isinstance(v, bool):
            return int(v)
    return default


def _extract_rw_metrics(k: Dict[str, Any]) -> Dict[str, int]:
    reports = k.get("smem_site_reports") or k.get("lds_site_reports") or k.get("sites") or []
    rd_sites = wr_sites = 0
    rd_conf = wr_conf = 0
    rd_hot = wr_hot = 0
    rd_max = wr_max = 1
    rd_excess = wr_excess = 0
    total_wf = 0
    for s in reports:
        if not isinstance(s, dict):
            continue
        op = str(s.get("opcode") or "")
        if "is_store" in s:
            is_st = bool(s["is_store"])
        elif "kind" in s:
            is_st = str(s.get("kind") or "").lower() in ("store", "atomic")
        else:
            is_st = _is_store_opcode(op)
        if is_st:
            wr_sites += 1
        else:
            rd_sites += 1
        if s.get("impact_tier") == "likely-ptxas-fused":
            total_wf += _first_present_int(s, ("total_wavefronts",), 1)
            continue
        way = int(s.get("max_way", 1) or 1)
        hot = bool(s.get("in_loop", False))
        ex = _first_present_int(
            s,
            ("excess_wavefronts", "extra_wavefronts", "stall_cycles", "excess_stall_cycles"),
            max(0, way - 1),
        )
        total_wf += _first_present_int(s, ("total_wavefronts",), 1 + ex)
        if way > 1 or ex > 0:
            if is_st:
                wr_conf += 1
                wr_max = max(wr_max, way)
                wr_excess += ex
                if hot:
                    wr_hot += 1
            else:
                rd_conf += 1
                rd_max = max(rd_max, way)
                rd_excess += ex
                if hot:
                    rd_hot += 1
    return {
        "rd_sites": rd_sites,
        "wr_sites": wr_sites,
        "rd_conflicts": rd_conf,
        "wr_conflicts": wr_conf,
        "rd_hot": rd_hot,
        "wr_hot": wr_hot,
        "rd_max_way": rd_max,
        "wr_max_way": wr_max,
        "rd_excess": rd_excess,
        "wr_excess": wr_excess,
        "total_sites": int(k.get("smem_sites_total") or k.get("lds_sites_total") or len(reports)),
        "computed_wf": total_wf,
    }


def _compare_ttgir_reports(before_doc: Dict[str, Any], after_doc: Dict[str, Any]) -> Dict[str, Any]:
    def _summarize(doc: Dict[str, Any]) -> Dict[str, Any]:
        allocs = [a for a in (doc.get("shared_allocs") or []) if isinstance(a, dict)]
        confs = sum(
            1 for a in allocs
            if a.get("bank_conflict_free") is False or a.get("valid") is False or int(a.get("max_way", 1) or 1) > 1
        )
        stalls = sum(int(a.get("stall_metric", 0) or 0) for a in allocs)
        tmem_bad = sum(1 for t in (doc.get("tmem_allocs") or []) if isinstance(t, dict) and t.get("valid") is False)
        errs = [str(e) for e in (doc.get("errors") or [])]
        return {"allocs": len(allocs), "conflicts": confs, "stalls": stalls, "tmem_bad": tmem_bad, "errors": errs}

    b = _summarize(before_doc)
    a = _summarize(after_doc)
    regressions: List[str] = []
    if a["conflicts"] > b["conflicts"] or a["stalls"] > b["stalls"]:
        regressions.append(
            f"[TTGIR CONFLICT REGRESSION] conflicts {b['conflicts']}->{a['conflicts']}, stalls {b['stalls']}->{a['stalls']}"
        )
    if a["tmem_bad"] > b["tmem_bad"]:
        regressions.append(f"[TMEM REGRESSION] invalid TMEM allocs {b['tmem_bad']}->{a['tmem_bad']}")
    new_errs = [e for e in a["errors"] if e not in b["errors"]]
    for e in new_errs:
        regressions.append(f"[NEW ERROR] <ttgir>: {e}")

    if regressions:
        status = "CONFLICT_REGRESSION" if (a["conflicts"] > b["conflicts"] or a["stalls"] > b["stalls"]) else "ERROR_REGRESSION"
    elif a["conflicts"] < b["conflicts"] or a["stalls"] < b["stalls"] or a["tmem_bad"] < b["tmem_bad"] or len(a["errors"]) < len(b["errors"]):
        status = "IMPROVED"
    else:
        status = "UNCHANGED"

    return {
        "passed": len(regressions) == 0,
        "isa": "ttgir",
        "dropped_kernels": [],
        "regressions": regressions,
        "kernels": [{
            "kernel": "<ttgir>",
            "status": status,
            "before_conflicts": b["conflicts"],
            "after_conflicts": a["conflicts"],
            "before_wavefronts": b["stalls"],
            "after_wavefronts": a["stalls"],
            "wavefront_delta": a["stalls"] - b["stalls"],
            "before_ops": {"b32": 0, "b64": 0, "b128": 0},
            "after_ops": {"b32": 0, "b64": 0, "b128": 0},
            "vectorization_regression": False,
            "wavefront_regression": a["stalls"] > b["stalls"],
            "load_regression": False,
            "store_regression": False,
            "spill_regression": False,
            "new_errors": new_errs,
        }],
    }


def _is_ttgir_doc(doc: Dict[str, Any]) -> bool:
    return doc.get("isa") == "ttgir" or ("shared_allocs" in doc and "kernels" not in doc)


_NUMERIC_GUARDRAIL_KEYS = (
    ("hot_numeric_slowpaths", "slowpath"),
    ("hot_accidental_fp64", "fp64"),
    ("hot_int_div", "int_div"),
    ("hot_fp16_scalar_ops", "fp16_devec"),
)


def _extract_numeric_guardrails(k: Dict[str, Any]) -> Dict[str, int]:
    """Extract hot-loop numeric lowering guardrail counters across PTX, SASS, and AMDGPU JSON."""
    st = k.get("stats") if isinstance(k.get("stats"), dict) else {}
    out: Dict[str, int] = {}
    for key, _label in _NUMERIC_GUARDRAIL_KEYS:
        val = k.get(key)
        if val is None:
            val = st.get(key, 0)
        out[key] = int(val or 0)
    return out


def _fmt_numeric_delta(b_num: Dict[str, int], a_num: Dict[str, int]) -> str:
    parts = []
    for key, label in _NUMERIC_GUARDRAIL_KEYS:
        bv, av = b_num.get(key, 0), a_num.get(key, 0)
        if bv or av:
            parts.append(f"{label} {bv}->{av}")
    return ", ".join(parts)


def compare_ptx_reports(before_doc: Dict[str, Any], after_doc: Dict[str, Any]) -> Dict[str, Any]:
    """Compare two TileCert JSON reports (PTX, AMDGPU, or TTGIR) before vs after a kernel patch
    for separate load/store bank-conflict regressions, vectorization splits, register spills,
    new safety/descriptor errors, and dropped kernels."""
    b_ttgir = _is_ttgir_doc(before_doc)
    a_ttgir = _is_ttgir_doc(after_doc)
    if b_ttgir != a_ttgir:
        return {
            "passed": False,
            "dropped_kernels": [],
            "regressions": [
                "[ISA MISMATCH] cannot compare a TTGIR report against a PTX/AMDGPU kernel report"
            ],
            "kernels": [],
        }
    if b_ttgir and a_ttgir:
        return _compare_ttgir_reports(before_doc, after_doc)

    b_kernels = [k for k in (before_doc.get("kernels") or []) if isinstance(k, dict)]
    a_kernels = [k for k in (after_doc.get("kernels") or []) if isinstance(k, dict)]
    a_by_name = {str(k.get("name", "")): k for k in a_kernels}
    b_names = {str(k.get("name", "")) for k in b_kernels}

    pairs: List[Tuple[str, Dict[str, Any], Dict[str, Any]]] = []
    dropped_kernels: List[str] = []
    matched_after: set[str] = set()
    for bk in b_kernels:
        nm = str(bk.get("name", "<kernel>"))
        if nm in a_by_name:
            pairs.append((nm, bk, a_by_name[nm]))
            matched_after.add(nm)
        else:
            dropped_kernels.append(nm)
    # Single-kernel fallback when before/after use different symbol names
    if not pairs and len(b_kernels) == 1 and len(a_kernels) == 1:
        nm = f"{b_kernels[0].get('name', '<before>')} -> {a_kernels[0].get('name', '<after>')}"
        pairs.append((nm, b_kernels[0], a_kernels[0]))
        matched_after.add(str(a_kernels[0].get("name", "")))
        dropped_kernels = []

    results: List[Dict[str, Any]] = []
    regressions: List[str] = []
    for dk in dropped_kernels:
        regressions.append(f"[DROPPED KERNEL] {dk} disappeared after patch")

    any_regression = bool(dropped_kernels)
    for ak in a_kernels:
        anm = str(ak.get("name", "<kernel>"))
        if anm in matched_after or anm in b_names:
            continue
        am_new = _extract_rw_metrics(ak)
        new_k_errs = [str(e) for e in (ak.get("errors") or [])]
        new_k_conf = int(ak.get("smem_sites_bank_conflicts", ak.get("lds_sites_bank_conflicts", am_new["rd_conflicts"] + am_new["wr_conflicts"])))
        if new_k_errs:
            any_regression = True
            for e in new_k_errs:
                regressions.append(f"[ADDED KERNEL ERROR] {anm}: {e}")
        if new_k_conf > 0:
            any_regression = True
            regressions.append(f"[ADDED KERNEL CONFLICT] {anm}: new kernel has {new_k_conf} bank conflict(s)")
    for nm, bk, ak in pairs:
        bm = _extract_rw_metrics(bk)
        am = _extract_rw_metrics(ak)

        b_conf = int(bk.get("smem_sites_bank_conflicts", bk.get("lds_sites_bank_conflicts", bm["rd_conflicts"] + bm["wr_conflicts"])))
        a_conf = int(ak.get("smem_sites_bank_conflicts", ak.get("lds_sites_bank_conflicts", am["rd_conflicts"] + am["wr_conflicts"])))
        b_wf = int(bk.get("total_smem_wavefronts", bk.get("total_lds_wavefronts", bm["computed_wf"])))
        a_wf = int(ak.get("total_smem_wavefronts", ak.get("total_lds_wavefronts", am["computed_wf"])))
        b_b32 = int(bk.get("smem_ops_b32", 0))
        a_b32 = int(ak.get("smem_ops_b32", 0))
        b_b64 = int(bk.get("smem_ops_b64", 0))
        a_b64 = int(ak.get("smem_ops_b64", 0))
        b_b128 = int(bk.get("smem_ops_b128", 0))
        a_b128 = int(ak.get("smem_ops_b128", 0))
        b_vec = b_b64 + b_b128
        a_vec = a_b64 + a_b128
        b_spills = int(bk.get("local_spill_ops") or bk.get("scratch_ops") or 0)
        a_spills = int(ak.get("local_spill_ops") or ak.get("scratch_ops") or 0)
        b_num = _extract_numeric_guardrails(bk)
        a_num = _extract_numeric_guardrails(ak)
        num_reg_fields = [
            (label, b_num[key], a_num[key])
            for key, label in _NUMERIC_GUARDRAIL_KEYS
            if a_num[key] > b_num[key]
        ]
        num_reg = bool(num_reg_fields)
        num_improved = any(a_num[key] < b_num[key] for key, _ in _NUMERIC_GUARDRAIL_KEYS)

        # Also check SASS histograms when available on both reports
        b_sass = bk.get("sass_smem_ops") or bk.get("stats")
        a_sass = ak.get("sass_smem_ops") or ak.get("stats")
        b_sass = b_sass if isinstance(b_sass, dict) else None
        a_sass = a_sass if isinstance(a_sass, dict) else None
        sass_vec_regressed = False
        sass_global_vec_regressed = False
        if b_sass and a_sass:
            b_sv = int(b_sass.get("lds_64", 0)) + int(b_sass.get("lds_128", 0)) + int(b_sass.get("sts_64", 0)) + int(b_sass.get("sts_128", 0))
            a_sv = int(a_sass.get("lds_64", 0)) + int(a_sass.get("lds_128", 0)) + int(a_sass.get("sts_64", 0)) + int(a_sass.get("sts_128", 0))
            b_s32 = int(b_sass.get("lds_32", 0)) + int(b_sass.get("sts_32", 0))
            a_s32 = int(a_sass.get("lds_32", 0)) + int(a_sass.get("sts_32", 0))
            sass_vec_regressed = (a_sv < b_sv) and (a_s32 > b_s32)
            b_gv = int(b_sass.get("ldg_64", 0)) + int(b_sass.get("ldg_128", 0)) + int(b_sass.get("stg_64", 0)) + int(b_sass.get("stg_128", 0))
            a_gv = int(a_sass.get("ldg_64", 0)) + int(a_sass.get("ldg_128", 0)) + int(a_sass.get("stg_64", 0)) + int(a_sass.get("stg_128", 0))
            b_gn = int(b_sass.get("ldg_narrow", 0)) + int(b_sass.get("stg_narrow", 0)) + int(b_sass.get("ldg_32", 0)) + int(b_sass.get("stg_32", 0))
            a_gn = int(a_sass.get("ldg_narrow", 0)) + int(a_sass.get("stg_narrow", 0)) + int(a_sass.get("ldg_32", 0)) + int(a_sass.get("stg_32", 0))
            sass_global_vec_regressed = (a_gv < b_gv) and (a_gn > b_gn)

        b_gdevec = int(bk.get("global_devec_bursts", 0))
        a_gdevec = int(ak.get("global_devec_bursts", 0))
        global_devec_reg = (a_gdevec > b_gdevec) or sass_global_vec_regressed

        vec_regressed = sass_vec_regressed or (
            (a_vec < b_vec) and (a_b32 > b_b32) and (a_wf >= b_wf)
        ) or (
            b_b128 > 0 and a_b128 < b_b128 and am["total_sites"] > bm["total_sites"]
            and (a_b32 > b_b32 or a_wf >= b_wf)
        ) or (
            b_b64 > 0 and a_b64 < b_b64 and a_b128 <= b_b128 and am["total_sites"] > bm["total_sites"]
            and (a_b32 > b_b32 or a_wf >= b_wf)
        )

        rd_improved = (am["rd_excess"] < bm["rd_excess"]) or (am["rd_max_way"] < bm["rd_max_way"])
        wr_improved = (am["wr_excess"] < bm["wr_excess"]) or (am["wr_max_way"] < bm["wr_max_way"])
        rd_reg = (
            am["rd_max_way"] > bm["rd_max_way"]
            or am["rd_excess"] > bm["rd_excess"]
            or am["rd_hot"] > bm["rd_hot"]
        )
        wr_reg = (
            am["wr_max_way"] > bm["wr_max_way"]
            or am["wr_excess"] > bm["wr_excess"]
            or am["wr_hot"] > bm["wr_hot"]
        )
        spill_reg = a_spills > b_spills
        wf_regressed = a_wf > b_wf
        conf_regressed = a_conf > b_conf

        b_errs = [str(e) for e in (bk.get("errors") or [])]
        a_errs = [str(e) for e in (ak.get("errors") or [])]
        new_errs = [e for e in a_errs if e not in b_errs]

        b_psites = bk.get("parametric_sites") or []
        a_psites = ak.get("parametric_sites") or []
        b_param_always_conf = sum(1 for p in b_psites if _is_parametric_always_conflict(p))
        a_param_always_conf = sum(1 for p in a_psites if _is_parametric_always_conflict(p))
        b_param_worst_way = max((int(p.get("worst_way", 1)) for p in b_psites), default=1)
        a_param_worst_way = max((int(p.get("worst_way", 1)) for p in a_psites), default=1)
        param_reg = (a_param_always_conf > b_param_always_conf) or (
            bool(b_psites) and a_param_worst_way > b_param_worst_way
        )
        param_improved = bool(b_psites) and (
            a_param_always_conf < b_param_always_conf or a_param_worst_way < b_param_worst_way
        )

        if vec_regressed:
            regressions.append(
                f"[VECTORIZATION REGRESSION] {nm}: ops(b32/b64/b128) {b_b32}/{b_b64}/{b_b128} -> {a_b32}/{a_b64}/{a_b128}"
            )
        if global_devec_reg:
            regressions.append(
                f"[GLOBAL DE-VECTORIZATION REGRESSION] {nm}: global devec bursts {b_gdevec}->{a_gdevec}"
            )
        if wr_reg:
            trap = " (2-sided buffer trap: loads improved while stores regressed)" if rd_improved else ""
            regressions.append(
                f"[STORE REGRESSION] {nm}: WR max {bm['wr_max_way']}w->{am['wr_max_way']}w, "
                f"hot {bm['wr_hot']}->{am['wr_hot']}, excess {bm['wr_excess']}->{am['wr_excess']}{trap}"
            )
        if rd_reg:
            trap = " (stores improved while loads regressed)" if wr_improved else ""
            regressions.append(
                f"[LOAD REGRESSION] {nm}: RD max {bm['rd_max_way']}w->{am['rd_max_way']}w, "
                f"hot {bm['rd_hot']}->{am['rd_hot']}, excess {bm['rd_excess']}->{am['rd_excess']}{trap}"
            )
        if spill_reg:
            regressions.append(f"[SPILL REGRESSION] {nm}: local spill ops {b_spills}->{a_spills}")
        for label, bv, av in num_reg_fields:
            regressions.append(f"[NUMERIC REGRESSION] {nm}: {label} {bv}->{av}")
        for e in new_errs:
            regressions.append(f"[NEW ERROR] {nm}: {e}")
        if wf_regressed and not (vec_regressed or rd_reg or wr_reg):
            regressions.append(f"[WAVEFRONT REGRESSION] {nm}: wavefronts {b_wf}->{a_wf}")
        if conf_regressed and not (rd_reg or wr_reg):
            regressions.append(f"[CONFLICT REGRESSION] {nm}: conflicts {b_conf}->{a_conf}")
        if param_reg:
            regressions.append(
                f"[PARAMETRIC REGRESSION] {nm}: parametric always_conflict {b_param_always_conf}->{a_param_always_conf}, "
                f"worst_way {b_param_worst_way}w->{a_param_worst_way}w"
            )

        if vec_regressed:
            status = "VECTORIZATION_REGRESSION"
            any_regression = True
        elif global_devec_reg:
            status = "GLOBAL_DEVEC_REGRESSION"
            any_regression = True
        elif wr_reg:
            status = "STORE_REGRESSION"
            any_regression = True
        elif rd_reg:
            status = "LOAD_REGRESSION"
            any_regression = True
        elif spill_reg:
            status = "SPILL_REGRESSION"
            any_regression = True
        elif num_reg:
            status = "NUMERIC_REGRESSION"
            any_regression = True
        elif new_errs:
            status = "ERROR_REGRESSION"
            any_regression = True
        elif param_reg:
            status = "PARAMETRIC_REGRESSION"
            any_regression = True
        elif wf_regressed:
            status = "WAVEFRONT_REGRESSION"
            any_regression = True
        elif conf_regressed:
            status = "CONFLICT_REGRESSION"
            any_regression = True
        elif a_wf < b_wf or a_conf < b_conf or rd_improved or wr_improved or param_improved or num_improved:
            status = "IMPROVED"
        else:
            status = "UNCHANGED"

        results.append({
            "kernel": nm,
            "status": status,
            "before_parametric_sites": len(b_psites),
            "after_parametric_sites": len(a_psites),
            "before_conflicts": b_conf,
            "after_conflicts": a_conf,
            "before_wavefronts": b_wf,
            "after_wavefronts": a_wf,
            "wavefront_delta": a_wf - b_wf,
            "before_ops": {"b32": b_b32, "b64": b_b64, "b128": b_b128},
            "after_ops": {"b32": a_b32, "b64": a_b64, "b128": a_b128},
            "before_rd": {"max_way": bm["rd_max_way"], "excess": bm["rd_excess"], "hot": bm["rd_hot"], "conflicts": bm["rd_conflicts"]},
            "after_rd": {"max_way": am["rd_max_way"], "excess": am["rd_excess"], "hot": am["rd_hot"], "conflicts": am["rd_conflicts"]},
            "before_wr": {"max_way": bm["wr_max_way"], "excess": bm["wr_excess"], "hot": bm["wr_hot"], "conflicts": bm["wr_conflicts"]},
            "after_wr": {"max_way": am["wr_max_way"], "excess": am["wr_excess"], "hot": am["wr_hot"], "conflicts": am["wr_conflicts"]},
            "before_spills": b_spills,
            "after_spills": a_spills,
            "before_numeric": b_num,
            "after_numeric": a_num,
            "new_errors": new_errs,
            "vectorization_regression": vec_regressed,
            "global_devectorization_regression": global_devec_reg,
            "wavefront_regression": wf_regressed,
            "load_regression": rd_reg,
            "store_regression": wr_reg,
            "spill_regression": spill_reg,
            "numeric_regression": num_reg,
            "parametric_regression": param_reg,
        })

    return {
        "passed": not any_regression,
        "dropped_kernels": dropped_kernels,
        "regressions": regressions,
        "kernels": results,
    }


compare_audit_reports = compare_ptx_reports


def _audit_single_for_compare(
    fpath: str,
    arch: str,
    lean_cli: str,
    tmpdir: str,
    tag: str,
    *,
    first_party_only: bool = False,
    includes: Optional[List[str]] = None,
    defines: Optional[List[str]] = None,
    threads: Optional[int] = None,
) -> Tuple[Optional[Dict[str, Any]], Optional[str]]:
    if not os.path.isfile(fpath):
        return None, f"file not found: {fpath}"
    low = fpath.lower()
    if low.endswith(".json"):
        try:
            doc = json.loads(Path(fpath).read_text(encoding="utf-8"))
            if isinstance(doc, dict) and ("kernels" in doc or "shared_allocs" in doc):
                return doc, None
            if isinstance(doc, dict) and isinstance(doc.get("files"), list) and doc["files"]:
                return doc["files"][0], None
            return None, f"unrecognized JSON audit report: {fpath}"
        except Exception as exc:
            return None, f"failed to read JSON {fpath}: {exc}"

    subcmd = "audit-ptx"
    artifact = fpath
    eff_arch = arch
    sass_ops: Optional[Dict[str, Dict[str, int]]] = None
    if low.endswith(".cu"):
        artifact = os.path.join(tmpdir, f"{tag}_{Path(fpath).stem}.ptx")
        ok, eff_arch, err = compile_cu_to_ptx(
            fpath, artifact, arch=arch, includes=includes or [], defines=defines or []
        )
        if not ok:
            return None, f"CUDA->PTX failed for {fpath}: {err}"
    elif low.endswith(".hip"):
        subcmd = "audit-amdgpu"
        artifact = os.path.join(tmpdir, f"{tag}_{Path(fpath).stem}.s")
        ok, eff_arch, err = compile_hip_to_asm(
            fpath, artifact, arch=arch, includes=includes or [], defines=defines or []
        )
        if not ok:
            return None, f"HIP->AMDGPU failed for {fpath}: {err}"
    elif low.endswith(".sass"):
        subcmd = "audit-sass"
    elif low.endswith((".s", ".amdgcn")):
        subcmd = "audit-amdgpu"
    elif low.endswith(".ttgir"):
        subcmd = "audit-ttgir"
    elif low.endswith(NVIDIA_BIN_EXTS) or ".so." in low or low.endswith(AMD_BIN_EXTS):
        jobs, err = _unpack_binary(fpath, tmpdir, 0 if tag == "before" else 1, arch)
        if err or not jobs:
            return None, err or f"no device IR found in binary {fpath}"
        subcmd, artifact, eff_arch = jobs[0]
        if not low.endswith(AMD_BIN_EXTS) and subcmd != "audit-sass":
            sass_ops = _extract_sass_smem_ops(fpath)
    elif low.endswith(".ptx"):
        if eff_arch == "auto":
            eff_arch = _detect_ptx_arch(_read_head(fpath, 8192))
    else:
        return None, f"unsupported file type for diff: {fpath}"

    rc, j_obj, _, stderr_txt = _run_lean_audit(
        lean_cli, subcmd, artifact,
        arch=None if eff_arch == "auto" else eff_arch,
        suggest_fix=False, hot_only=False, strict=False,
        assumes=[], cert_path=None, want_sarif=False,
        first_party_only=first_party_only,
        lint=True,
        threads=threads,
    )
    if j_obj is None:
        return None, f"tilecert-lean exited {rc}: {stderr_txt}"
    if sass_ops:
        j_obj["sass_smem_ops"] = sass_ops
        for k in j_obj.get("kernels") or []:
            if isinstance(k, dict) and k.get("name") in sass_ops:
                k["sass_smem_ops"] = sass_ops[k["name"]]
    return j_obj, None


def cmd_diff(argv: List[str]) -> int:
    p = argparse.ArgumentParser(
        prog="tilecert diff",
        description="Compare before/after PTX, AMDGPU .s, TTGIR, .cu/.hip, binaries, or audit JSON for load/store bank conflicts, vectorization splits, spills, and safety regressions.",
    )
    p.add_argument("before", help="Baseline .ptx, .s, .ttgir, .cu, .hip, .cubin, .hsaco, or audit JSON")
    p.add_argument("after", help="Patched .ptx, .s, .ttgir, .cu, .hip, .cubin, .hsaco, or audit JSON")
    p.add_argument("--arch", default="auto", help="Target arch (auto, sm_80, sm_90a, sm_100a, sm_120, gfx942, gfx950)")
    p.add_argument("-I", "--include", action="append", default=[], help="Include directory for .cu/.hip compilation")
    p.add_argument("-D", "--define", action="append", default=[], help="Preprocessor macro for .cu/.hip compilation")
    p.add_argument("--first-party-only", action="store_true", help="Skip third-party library headers (CUB/Thrust/rocPRIM) during audit")
    g_fmt = p.add_mutually_exclusive_group()
    g_fmt.add_argument("--json", dest="json_out", action="store_true", help="Print comparison report as JSON")
    g_fmt.add_argument("--markdown", action="store_true", help="Print comparison report as a Markdown table")
    args = p.parse_args(argv)

    lean_cli = _find_lean_cli()
    if not lean_cli and not (args.before.lower().endswith(".json") and args.after.lower().endswith(".json")):
        print(_lean_cli_missing_msg(), file=sys.stderr)
        return 2

    diff_threads = max(1, available_cpus() // 2)
    with tempfile.TemporaryDirectory(prefix="tilecert_cmp_") as tmpdir:
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            fb = pool.submit(
                _audit_single_for_compare,
                args.before, args.arch, lean_cli or "", tmpdir, "before",
                first_party_only=args.first_party_only, includes=args.include, defines=args.define,
                threads=diff_threads,
            )
            fa = pool.submit(
                _audit_single_for_compare,
                args.after, args.arch, lean_cli or "", tmpdir, "after",
                first_party_only=args.first_party_only, includes=args.include, defines=args.define,
                threads=diff_threads,
            )
            b_doc, b_err = fb.result()
            a_doc, a_err = fa.result()
        if b_doc is None:
            print(f"ERROR: {b_err}", file=sys.stderr)
            return 2
        if a_doc is None:
            print(f"ERROR: {a_err}", file=sys.stderr)
            return 2

    report = compare_ptx_reports(b_doc, a_doc)
    if args.json_out:
        print(json.dumps(report, indent=2))
    elif args.markdown:
        has_numeric = any(
            any((k.get("before_numeric") or {}).values()) or any((k.get("after_numeric") or {}).values())
            for k in report["kernels"]
        )
        if has_numeric:
            print("| Kernel | Status | Wavefronts | RD Conflicts | WR Conflicts | Spills | Numeric | Ops (`b32/b64/b128`) |")
            print("|---|---|---:|---:|---:|---:|---|---|")
        else:
            print("| Kernel | Status | Wavefronts | RD Conflicts | WR Conflicts | Spills | Ops (`b32/b64/b128`) |")
            print("|---|---|---:|---:|---:|---:|---|")
        for k in report["kernels"]:
            bo, ao = k["before_ops"], k["after_ops"]
            rd = f"{k['before_rd']['max_way']}w→{k['after_rd']['max_way']}w" if "before_rd" in k else "—"
            wr = f"{k['before_wr']['max_way']}w→{k['after_wr']['max_way']}w" if "before_wr" in k else "—"
            sp = f"{k.get('before_spills', 0)}→{k.get('after_spills', 0)}"
            ops = f"`{bo['b32']}/{bo['b64']}/{bo['b128']}` → `{ao['b32']}/{ao['b64']}/{ao['b128']}`"
            if has_numeric:
                num_col = _fmt_numeric_delta(k.get("before_numeric") or {}, k.get("after_numeric") or {}) or "—"
                print(
                    f"| `{k['kernel']}` | {k['status']} | {k['before_wavefronts']}→{k['after_wavefronts']} ({k['wavefront_delta']:+d}) "
                    f"| {rd} | {wr} | {sp} | {num_col} | {ops} |"
                )
            else:
                print(
                    f"| `{k['kernel']}` | {k['status']} | {k['before_wavefronts']}→{k['after_wavefronts']} ({k['wavefront_delta']:+d}) "
                    f"| {rd} | {wr} | {sp} | {ops} |"
                )
        for reg in report.get("regressions") or []:
            print(f"\n- {reg}")
    else:
        for k in report["kernels"]:
            bo = k["before_ops"]
            ao = k["after_ops"]
            rw_sfx = ""
            if "before_rd" in k and "before_wr" in k:
                brd, ard = k["before_rd"], k["after_rd"]
                bwr, awr = k["before_wr"], k["after_wr"]
                rw_sfx = (
                    f" RD {brd['max_way']}w({brd['excess']})->{ard['max_way']}w({ard['excess']})"
                    f" WR {bwr['max_way']}w({bwr['excess']})->{awr['max_way']}w({awr['excess']})"
                )
            spill_sfx = ""
            if k.get("before_spills") or k.get("after_spills"):
                spill_sfx = f" spills {k['before_spills']}->{k['after_spills']}"
            num_delta = _fmt_numeric_delta(k.get("before_numeric") or {}, k.get("after_numeric") or {})
            num_sfx = f" numeric({num_delta})" if num_delta else ""
            print(
                f"[{k['status']}] {k['kernel']}: "
                f"wavefronts {k['before_wavefronts']}->{k['after_wavefronts']} ({k['wavefront_delta']:+d}) "
                f"conflicts {k['before_conflicts']}->{k['after_conflicts']}{rw_sfx}{spill_sfx}{num_sfx} "
                f"ops(b32/b64/b128) {bo['b32']}/{bo['b64']}/{bo['b128']} -> {ao['b32']}/{ao['b64']}/{ao['b128']}"
            )
        for reg in report.get("regressions") or []:
            print(f"  {reg}")
    return 0 if report["passed"] else 1
