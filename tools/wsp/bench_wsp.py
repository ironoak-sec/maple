#!/usr/bin/env python3
"""Read-only benchmark runner for WSP MAPLENN models via `target/release/maple`.

Strictly evaluation-only: NEVER imported by `wsp_analytic_circuit.py` or `wsp_weight_surgeon.py`.
Reports BOTH:
  - Official `evaluate.py` Strict & Relaxed Youden J, TP/FP/TN/FN, TPR/FPR/Prec/F1.
  - CASTLE-C250 per-alert CASTLE Score (paper formula: TP = +5 + B(cwe), TN = +2, FP = -1,
    matching MITRE Top-25 bonus B(r) = 5 - (r - 1)/5 for r in 1..25, max 1250, no-op 200).
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
BENCH_ROOT = Path(os.environ.get("IRONOAK_SAST_BENCH", str(REPO_ROOT.parent / "ironoak-sast-bench")))
MAPLE_BIN = Path(os.environ.get("MAPLE_BIN", str(REPO_ROOT / "target" / "release" / "maple")))
CASTLE_DIR = BENCH_ROOT / "corpora" / "castle_c250" / "CASTLE-C250"
CASTLE_JSON = BENCH_ROOT / "corpora" / "castle_c250" / "CASTLE-C250.json"
OWASP_JAVA_DIR = BENCH_ROOT / "corpora" / "external" / "owasp-benchmark-java" / "src" / "main" / "java"
OWASP_PY_DIR = BENCH_ROOT / "corpora" / "external" / "owasp-benchmark-python" / "testcode"

sys.path.insert(0, str(BENCH_ROOT / "scripts"))
import evaluate  # type: ignore  # noqa: E402

# MITRE 2024 CWE Top 25 rankings (used strictly for CASTLE Score bonus reporting).
MITRE_TOP25_2024 = {
    "79": 1, "787": 2, "89": 3, "352": 4, "22": 5,
    "125": 6, "78": 7, "416": 8, "862": 9, "434": 10,
    "94": 11, "20": 12, "77": 13, "287": 14, "269": 15,
    "502": 16, "200": 17, "863": 18, "918": 19, "119": 20,
    "476": 21, "798": 22, "190": 23, "400": 24, "306": 25,
}


def castle_bonus(cwe: str) -> float:
    r = MITRE_TOP25_2024.get(str(cwe).lstrip("CWE-"))
    if r is None:
        return 0.0
    return 5.0 - (r - 1) / 5.0


def run_maple_scan(
    target: Path,
    sarif_out: Path,
    nn_model: Optional[str] = None,
    nn_threshold: float = 0.5,
    lang: Optional[str] = None,
) -> float:
    cmd = [str(MAPLE_BIN), "scan", str(target.relative_to(BENCH_ROOT)), "-f", "sarif", "-o", str(sarif_out)]
    if lang:
        cmd += ["--lang", lang]
    if nn_model:
        cmd += ["--nn-model", nn_model, "--nn-threshold", str(nn_threshold)]
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=str(BENCH_ROOT), capture_output=True, text=True)
    dt = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(f"maple failed ({proc.returncode}): {proc.stderr[:500]}")
    return dt


def parse_sarif_alerts(sarif_path: Path) -> Tuple[Dict[str, List[str]], int]:
    """Returns ({basename: [cwe_num, ...]}, total_alerts)."""
    data = json.loads(sarif_path.read_text(encoding="utf-8"))
    by_file: Dict[str, List[str]] = {}
    total = 0
    for run in data.get("runs", []):
        rule_cwe: Dict[str, str] = {}
        for r in run.get("tool", {}).get("driver", {}).get("rules", []):
            rid = r.get("id", "")
            cwe = ""
            for tag in r.get("properties", {}).get("tags", []):
                if isinstance(tag, str) and tag.upper().startswith("CWE-"):
                    cwe = evaluate.normalize_cwe_num(tag)
                    break
            if not cwe:
                props_cwe = r.get("properties", {}).get("cwe", "")
                if props_cwe:
                    cwe = evaluate.normalize_cwe_num(str(props_cwe))
            rule_cwe[rid] = cwe
        for res in run.get("results", []):
            rid = res.get("ruleId", "")
            cwe = rule_cwe.get(rid, "")
            locs = res.get("locations", [])
            if not locs:
                continue
            uri = locs[0].get("physicalLocation", {}).get("artifactLocation", {}).get("uri", "")
            fname = Path(uri).name
            by_file.setdefault(fname, []).append(cwe)
            total += 1
    return by_file, total


def compute_castle_scores(sarif_path: Path) -> dict:
    """Computes both exact-CWE and family-matched per-alert CASTLE Score."""
    meta = json.loads(CASTLE_JSON.read_text(encoding="utf-8"))
    alerts_by_file, total_alerts = parse_sarif_alerts(sarif_path)

    def score_mode(use_family: bool) -> dict:
        tp = tn = fp_alerts = fn = 0
        score = 0.0
        for t in meta.get("tests", []):
            fname = t["name"]
            cwe = evaluate.normalize_cwe_num(str(t["cwe"]))
            exp_fam = evaluate.infer_family("", cwe)
            vuln = bool(t["vulnerable"])
            found_cwes = alerts_by_file.get(fname, [])
            if not vuln:
                if not found_cwes:
                    tn += 1
                    score += 2.0
                else:
                    fp_alerts += len(found_cwes)
                    score -= float(len(found_cwes))
            else:
                matched = False
                extra_fp = 0
                for fc in found_cwes:
                    is_hit = (evaluate.infer_family("", fc) == exp_fam) if use_family else (fc == cwe)
                    if is_hit and not matched:
                        matched = True
                    else:
                        extra_fp += 1
                if matched:
                    tp += 1
                    score += 5.0 + castle_bonus(cwe)
                else:
                    fn += 1
                fp_alerts += extra_fp
                score -= float(extra_fp)
        return {
            "TP": tp,
            "TN": tn,
            "FP_alerts": fp_alerts,
            "FN": fn,
            "castle_score": round(score, 2),
        }

    return {
        "total_alerts": total_alerts,
        "exact_cwe": score_mode(use_family=False),
        "family": score_mode(use_family=True),
    }


def eval_track_via_evaluate_py(track: str, sarif_path: Path) -> dict:
    cases = {
        "castle_c250": evaluate.load_castle_c250,
        "owasp_java": evaluate.load_owasp_java,
        "owasp_python": evaluate.load_owasp_python,
    }[track]()
    findings_by_file = evaluate.parse_sarif(sarif_path)
    res = evaluate.evaluate_sarif(cases, findings_by_file, "maple")
    s = res["overall"]["strict"]
    r = res["overall"]["relaxed"]
    return {
        "strict": {k: s[k] for k in ("tp", "fp", "tn", "fn", "tpr", "fpr", "precision", "f1", "youden")},
        "relaxed": {k: r[k] for k in ("tp", "fp", "tn", "fn", "tpr", "fpr", "precision", "f1", "youden")},
    }


def fmt_eval_row(label: str, dt: float, castle: dict, ev: dict) -> str:
    s = ev["strict"]
    fam = castle["family"]
    exc = castle["exact_cwe"]
    return (
        f"{label:38s} | {dt:5.2f}s | alerts={castle['total_alerts']:3d} | "
        f"Fam={fam['castle_score']:7.1f} (TP={fam['TP']:3d} TN={fam['TN']:3d} FP={fam['FP_alerts']:3d}) | "
        f"Exc={exc['castle_score']:7.1f} (TP={exc['TP']:3d} TN={exc['TN']:3d} FP={exc['FP_alerts']:3d}) | "
        f"Strict J={s['youden']*100:+5.1f}% (TPR={s['tpr']*100:4.1f}% FPR={s['fpr']*100:4.1f}% F1={s['f1']*100:4.1f}%)"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Benchmark MAPLENN models via release maple binary.")
    parser.add_argument("--models", nargs="*", default=[])
    parser.add_argument("--thresholds", nargs="*", type=float, default=[0.003, 0.01, 0.05, 0.1, 0.3, 0.5])
    parser.add_argument("--include-stage1", action="store_true")
    parser.add_argument("--owasp-model", default=None)
    parser.add_argument("--owasp-threshold", type=float, default=0.05)
    parser.add_argument("--out-json", default=None)
    args = parser.parse_args()

    results = []
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        if args.include_stage1:
            sp = td_p / "stage1.sarif"
            dt = run_maple_scan(CASTLE_DIR, sp, nn_model=None, lang="c")
            cs = compute_castle_scores(sp)
            ev = eval_track_via_evaluate_py("castle_c250", sp)
            print(fmt_eval_row("stage1-only", dt, cs, ev))
            results.append({"label": "stage1-only", "elapsed_s": round(dt, 3), "castle": cs, "eval": ev})

        for spec in args.models:
            # Allow "path:thr" or "path" (sweeps --thresholds)
            if ":" in spec:
                mpath, thr_s = spec.rsplit(":", 1)
                thrs = [float(thr_s)]
            else:
                mpath = spec
                thrs = args.thresholds
            mname = Path(mpath).stem
            for thr in thrs:
                sp = td_p / f"{mname}_{thr}.sarif"
                dt = run_maple_scan(CASTLE_DIR, sp, nn_model=mpath, nn_threshold=thr, lang="c")
                cs = compute_castle_scores(sp)
                ev = eval_track_via_evaluate_py("castle_c250", sp)
                label = f"{mname}@{thr}"
                print(fmt_eval_row(label, dt, cs, ev))
                results.append({"label": label, "model": mpath, "threshold": thr, "elapsed_s": round(dt, 3), "castle": cs, "eval": ev})

        if args.owasp_model:
            print("\n--- OWASP Regression Checks ---")
            for track, tdir, lang in (
                ("owasp_java", OWASP_JAVA_DIR, "java"),
                ("owasp_python", OWASP_PY_DIR, "python"),
            ):
                sp = td_p / f"{track}.sarif"
                dt = run_maple_scan(tdir, sp, nn_model=args.owasp_model, nn_threshold=args.owasp_threshold, lang=lang)
                ev = eval_track_via_evaluate_py(track, sp)
                s = ev["strict"]
                print(
                    f"  {track:14s} ({Path(args.owasp_model).stem}@{args.owasp_threshold}) | {dt:5.2f}s | "
                    f"Strict J={s['youden']*100:+5.1f}% TP={s['tp']} FP={s['fp']} TN={s['tn']} FN={s['fn']} "
                    f"TPR={s['tpr']*100:.1f}% FPR={s['fpr']*100:.1f}% F1={s['f1']*100:.1f}%"
                )
                results.append({"track": track, "model": args.owasp_model, "threshold": args.owasp_threshold, "elapsed_s": round(dt, 3), "eval": ev})

    if args.out_json:
        Path(args.out_json).write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
