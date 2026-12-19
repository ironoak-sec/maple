#!/usr/bin/env python3
"""WSP Deliverable 2: Direct Weight-Space Surgeon, Interpreter & TIES/SLERP Fuser.

Pure Python + NumPy (zero PyTorch, zero gradient descent, zero benchmark data!):
  1. Verifies exact MAPLENN1 (Q8_0) & MAPLENN2 (Q4_0) round-trip parity.
  2. Interprets weight spaces of the 4L and 12L UniXcoder SAST model families:
     - Pairwise cosine similarities of `cls_out` decision vectors w_dec = W[1] - W[0]
       and layer-by-layer weight tensors (linear-mode connectivity audit).
     - Exact SVD spectrum, Roy-Vetterli effective rank, 90%-energy rank, condition ratio.
     - Logit-lens projection (`cls_dense.T @ w_dec`) onto `word_embeddings` showing top
       VULN-aligned and SAFE-aligned vocabulary tokens directly from weights.
  3. Zero-gradient multi-model weight-space fusion in common f32 space:
     - Weighted SLERP (spherical linear interpolation) on normalized matrices/heads.
     - TIES-Merging (trim, elect consensus sign, disjoint mean) around consensus/anchor.
     - Exact geometric decision-vector norm restoration (variance preservation after merge).
     - Gavish-Donoho / energy-preserving SVD spectral denoising on top-layer / head matrices.
  4. Re-quantizes fused f32 models directly into MAPLENN2 (Q4_0_F32).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

from maplenn_io import (
    BpeTokenizer,
    FORMAT_VERSION_V2,
    LayerF32,
    MAGIC_V2,
    MapleNnModel,
    QUANT_Q4_0_F32,
    QUANT_Q8_0_F32,
    format_ast_sast_input,
    forward_tokens,
    read_maplenn,
    write_maplenn,
)


DEFAULT_MODELS_DIR = Path.home() / "Downloads"
WSP_DIR = Path(__file__).resolve().parent

MODELS_4L = [
    ("qwen7b-clean-4l", str(DEFAULT_MODELS_DIR / "sast-4l-qwen7b-clean-q4.maplenn")),
    ("qwen7b-full-4l", str(DEFAULT_MODELS_DIR / "sast-4l-qwen7b-q4.maplenn")),
    ("v3-4l", str(DEFAULT_MODELS_DIR / "sast-4l-v3-q4.maplenn")),
]

MODELS_12L = [
    ("unixcoder-v2-12l-q8", str(DEFAULT_MODELS_DIR / "sast-unixcoder-v2-q8.maplenn")),
    ("qwen7b-clean-12l-q4", str(DEFAULT_MODELS_DIR / "sast-12l-qwen7b-clean-q4.maplenn")),
    ("qwen7b-full-12l-q4", str(DEFAULT_MODELS_DIR / "sast-12l-qwen7b-q4.maplenn")),
]


# ---------------------------------------------------------------------------
# Linear Algebra & Spectral Analysis Helpers
# ---------------------------------------------------------------------------

def cosine_sim(a: np.ndarray, b: np.ndarray) -> float:
    fa = a.astype(np.float64).ravel()
    fb = b.astype(np.float64).ravel()
    na = float(np.linalg.norm(fa))
    nb = float(np.linalg.norm(fb))
    if na == 0.0 or nb == 0.0:
        return 0.0
    return float(np.dot(fa, fb) / (na * nb))


def decision_vector(model: MapleNnModel) -> np.ndarray:
    assert model.cls_out_w is not None
    return (model.cls_out_w[1] - model.cls_out_w[0]).astype(np.float64)


def spectral_stats(mat: np.ndarray) -> dict:
    """Computes exact singular value spectrum & Roy-Vetterli effective rank."""
    s = np.linalg.svd(mat.astype(np.float64), compute_uv=False)
    s_sum = float(np.sum(s))
    s_sq = s * s
    e_total = float(np.sum(s_sq))
    if s_sum <= 0.0 or e_total <= 0.0:
        return {
            "shape": list(mat.shape),
            "eff_rank": 0.0,
            "rank_90": 0,
            "rank_99": 0,
            "s1": 0.0,
            "s5": 0.0,
            "s10": 0.0,
            "cond_s1_smin": 0.0,
            "gd_thresh": 0.0,
            "gd_keep_rank": 0,
        }
    p = s / s_sum
    p = p[p > 1e-15]
    eff_rank = float(np.exp(-np.sum(p * np.log(p))))
    cum_e = np.cumsum(s_sq) / e_total
    rank_90 = int(np.searchsorted(cum_e, 0.90) + 1)
    rank_99 = int(np.searchsorted(cum_e, 0.99) + 1)
    # Gavish-Donoho (2014) optimal hard threshold for unknown noise level (beta-adjusted approx)
    m, n = sorted(mat.shape)
    beta = m / n
    omega = 0.56 * (beta ** 3) - 0.95 * (beta ** 2) + 1.82 * beta + 1.43
    gd_thresh = float(omega * np.median(s))
    gd_keep = int(np.sum(s >= gd_thresh))
    return {
        "shape": [int(mat.shape[0]), int(mat.shape[1])],
        "eff_rank": round(eff_rank, 2),
        "rank_90": rank_90,
        "rank_99": rank_99,
        "s1": round(float(s[0]), 4),
        "s5": round(float(s[min(4, len(s) - 1)]), 4),
        "s10": round(float(s[min(9, len(s) - 1)]), 4),
        "cond_s1_smin": round(float(s[0] / max(s[-1], 1e-12)), 2),
        "gd_thresh": round(gd_thresh, 4),
        "gd_keep_rank": gd_keep,
    }


def top_aligned_tokens(model: MapleNnModel, top_k: int = 12) -> dict:
    """Projects w_dec through cls_dense.T onto word_embeddings (linearized logit lens).

    Returns top VULN-aligned and SAFE-aligned tokens (excluding raw special/control tokens).
    """
    assert model.word_embeddings is not None and model.cls_dense_w is not None
    w_dec = decision_vector(model)
    # Back-project through cls_dense linear map (first-order logit lens into hidden space)
    with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
        lens_dir = model.cls_dense_w.astype(np.float64).T @ w_dec
    emb = model.word_embeddings.astype(np.float64)
    # Also compute direct w_dec cosine alignment (measures raw residual coordinate alignment)
    norms_e = np.linalg.norm(emb, axis=1)
    norms_e = np.where(norms_e == 0.0, 1.0, norms_e)

    def pick(direction: np.ndarray) -> Tuple[List[Tuple[str, float]], List[Tuple[str, float]]]:
        dn = float(np.linalg.norm(direction))
        if dn == 0.0:
            return [], []
        with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
            scores = (emb @ direction) / (norms_e * dn)
        order = np.argsort(scores)
        safe_idx = order[:top_k]
        vuln_idx = order[-top_k:][::-1]

        def fmt(idxs: np.ndarray) -> List[Tuple[str, float]]:
            out = []
            for i in idxs:
                tok = model.vocab[int(i)] if int(i) < len(model.vocab) else f"<{i}>"
                out.append((tok, round(float(scores[i]), 4)))
            return out

        return fmt(vuln_idx), fmt(safe_idx)

    direct_vuln, direct_safe = pick(w_dec)
    lens_vuln, lens_safe = pick(lens_dir)
    return {
        "w_dec_norm": round(float(np.linalg.norm(w_dec)), 4),
        "cls_out_bias": [round(float(v), 4) for v in model.cls_out_b],
        "direct_vuln": direct_vuln,
        "direct_safe": direct_safe,
        "logit_lens_vuln": lens_vuln,
        "logit_lens_safe": lens_safe,
    }


def verify_round_trip(path: str, label: str, tmp_dir: Path) -> dict:
    """Checks exact read -> dequantize -> requantize -> write parity against original model."""
    m_orig = read_maplenn(path, dequantize=True)
    tmp_path = tmp_dir / f"rt_{label}.maplenn"
    write_maplenn(tmp_path, m_orig, quant_type=m_orig.quant_type, use_raw=False)
    m_rt = read_maplenn(tmp_path, dequantize=True)

    # Check exact weight diff (should be ~0 for same quant_type because quantize matches Rust format.rs!)
    max_w_diff = 0.0
    max_w_diff = max(max_w_diff, float(np.max(np.abs(m_orig.word_embeddings - m_rt.word_embeddings))))
    max_w_diff = max(max_w_diff, float(np.max(np.abs(m_orig.cls_dense_w - m_rt.cls_dense_w))))
    max_w_diff = max(max_w_diff, float(np.max(np.abs(m_orig.cls_out_w - m_rt.cls_out_w))))
    for l0, l1 in zip(m_orig.layers_f32, m_rt.layers_f32):
        for name in ("wq", "wk", "wv", "wo", "ff1_w", "ff2_w"):
            max_w_diff = max(max_w_diff, float(np.max(np.abs(getattr(l0, name) - getattr(l1, name)))))

    # Check exact logit diff on synthetic textbook C prompts (zero benchmark data!)
    tok = BpeTokenizer(m_orig.vocab, m_orig.merges, m_orig.config)
    prompts = [
        format_ast_sast_input("c", "maple/buffer-overflow", "void f(char *s) { char b[16]; >>> strcpy(b, s); }"),
        format_ast_sast_input("c", "maple/null-deref", "void f(int *p) { >>> if (p == NULL) return; *p = 1; }"),
    ]
    max_logit_diff = 0.0
    max_prob_diff = 0.0
    for p in prompts:
        ids = tok.encode(p, max_seq_len=128)
        l_o, pr_o, _ = forward_tokens(m_orig, ids, quantize_activations=True)
        l_r, pr_r, _ = forward_tokens(m_rt, ids, quantize_activations=True)
        max_logit_diff = max(max_logit_diff, float(np.max(np.abs(l_o - l_r))))
        max_prob_diff = max(max_prob_diff, float(np.max(np.abs(pr_o - pr_r))))
    tmp_path.unlink(missing_ok=True)
    return {
        "model": label,
        "quant_type": "Q8_0" if m_orig.quant_type == QUANT_Q8_0_F32 else "Q4_0",
        "max_weight_abs_diff": max_w_diff,
        "max_logit_abs_diff": max_logit_diff,
        "max_prob_abs_diff": max_prob_diff,
    }


def interpret_family(family_name: str, model_specs: Sequence[Tuple[str, str]]) -> Tuple[dict, List[MapleNnModel]]:
    """Computes full weight-space interpretation report for a shared-basin model family."""
    models = [read_maplenn(p, dequantize=True) for _, p in model_specs]
    names = [n for n, _ in model_specs]
    n_m = len(models)

    # 1. Decision-vector pairwise cosine similarities
    w_decs = [decision_vector(m) for m in models]
    cls_out_cos: Dict[str, float] = {}
    cls_dense_cos: Dict[str, float] = {}
    emb_cos: Dict[str, float] = {}
    layer_mean_cos: List[dict] = []
    for i in range(n_m):
        for j in range(i + 1, n_m):
            key = f"{names[i]} <-> {names[j]}"
            cls_out_cos[key] = round(cosine_sim(w_decs[i], w_decs[j]), 4)
            cls_dense_cos[key] = round(cosine_sim(models[i].cls_dense_w, models[j].cls_dense_w), 4)
            emb_cos[key] = round(cosine_sim(models[i].word_embeddings, models[j].word_embeddings), 4)

    n_layers = models[0].config.num_layers
    for l_idx in range(n_layers):
        row = {"layer": l_idx}
        for i in range(n_m):
            for j in range(i + 1, n_m):
                key = f"{names[i]}<->{names[j]}"
                vals = [
                    cosine_sim(getattr(models[i].layers_f32[l_idx], k), getattr(models[j].layers_f32[l_idx], k))
                    for k in ("wq", "wk", "wv", "wo", "ff1_w", "ff2_w")
                ]
                row[key] = round(float(np.mean(vals)), 4)
        layer_mean_cos.append(row)

    # 2. Layer-by-layer SVD effective rank (on primary model + summary across family)
    per_model_spectra: Dict[str, List[dict]] = {}
    for name, m in zip(names, models):
        specs = []
        for l_idx in range(n_layers):
            lf = m.layers_f32[l_idx]
            specs.append(
                {
                    "layer": l_idx,
                    "wq": spectral_stats(lf.wq)["eff_rank"],
                    "wk": spectral_stats(lf.wk)["eff_rank"],
                    "wv": spectral_stats(lf.wv)["eff_rank"],
                    "wo": spectral_stats(lf.wo)["eff_rank"],
                    "ff1": spectral_stats(lf.ff1_w)["eff_rank"],
                    "ff2": spectral_stats(lf.ff2_w)["eff_rank"],
                }
            )
        per_model_spectra[name] = specs

    primary_head_spec = {
        name: spectral_stats(m.cls_dense_w) for name, m in zip(names, models)
    }

    # 3. Top aligned vocabulary tokens (direct w_dec + logit lens)
    token_align = {name: top_aligned_tokens(m, top_k=10) for name, m in zip(names, models)}

    report = {
        "family": family_name,
        "models": names,
        "num_layers": n_layers,
        "cls_out_w_dec_cosine": cls_out_cos,
        "cls_dense_cosine": cls_dense_cos,
        "word_embeddings_cosine": emb_cos,
        "layer_mean_cosine": layer_mean_cos,
        "cls_dense_spectra": primary_head_spec,
        "layer_effective_ranks": per_model_spectra,
        "token_alignments": token_align,
    }
    return report, models


# ---------------------------------------------------------------------------
# Weight-Space Fusion Operators (Zero Gradient Descent!)
# ---------------------------------------------------------------------------

def slerp_tensor(a: np.ndarray, b: np.ndarray, t: float) -> np.ndarray:
    """Spherical Linear Interpolation (SLERP) preserving Frobenius norm smoothly."""
    fa = a.astype(np.float64)
    fb = b.astype(np.float64)
    na = float(np.linalg.norm(fa))
    nb = float(np.linalg.norm(fb))
    if na < 1e-12 or nb < 1e-12:
        return ((1.0 - t) * fa + t * fb).astype(np.float32)
    ua = fa / na
    ub = fb / nb
    dot = float(np.clip(np.sum(ua * ub), -1.0, 1.0))
    theta = float(np.arccos(dot))
    if theta < 1e-4:
        merged_dir = (1.0 - t) * ua + t * ub
    else:
        sin_t = np.sin(theta)
        merged_dir = (np.sin((1.0 - t) * theta) / sin_t) * ua + (np.sin(t * theta) / sin_t) * ub
    target_norm = (1.0 - t) * na + t * nb
    mn = float(np.linalg.norm(merged_dir))
    if mn < 1e-12:
        return ((1.0 - t) * fa + t * fb).astype(np.float32)
    return (merged_dir * (target_norm / mn)).astype(np.float32)


def ties_merge_tensors(
    tensors: Sequence[np.ndarray],
    weights: Sequence[float],
    density: float = 0.70,
    base_idx: Optional[int] = None,
) -> np.ndarray:
    """TIES-Merging (Trim, Elect Sign, Disjoint Merge) in pure NumPy.

    If `base_idx` is None, uses the weighted mean as the consensus reference frame
    (symmetric across models in the same pretrained basin); otherwise treats
    `tensors[base_idx]` as the base anchor and computes task vectors relative to it.
    """
    w = np.asarray(weights, dtype=np.float64)
    w = w / np.sum(w)
    arrs = [t.astype(np.float64) for t in tensors]
    if base_idx is None:
        base = sum(wi * ai for wi, ai in zip(w, arrs))
        deltas = [ai - base for ai in arrs]
    else:
        base = arrs[base_idx]
        deltas = [ai - base for ai in arrs]

    # Step 1: Trim each task vector to top-`density` fraction by magnitude.
    trimmed = []
    for d in deltas:
        if density >= 0.999:
            trimmed.append(d)
        else:
            flat_abs = np.abs(d).ravel()
            k = max(1, int(round(density * flat_abs.size)))
            # Fast partition threshold
            thr = np.partition(flat_abs, flat_abs.size - k)[flat_abs.size - k]
            trimmed.append(np.where(np.abs(d) >= thr, d, 0.0))

    # Step 2: Elect consensus sign by weighted total magnitude sum.
    weighted_sum = sum(wi * ti for wi, ti in zip(w, trimmed))
    elected_sign = np.sign(weighted_sum)

    # Step 3: Disjoint weighted mean over task vectors agreeing with elected sign.
    # When `base_idx is not None`, deltas[base_idx] == 0 so normalizing only over non-zero
    # agreeing deltas would cancel out (1 - w_base) and overwrite `base`! Scaling by
    # sum(w[i] for i != base_idx) keeps the exact task-vector mixing weight relative to base.
    num = np.zeros_like(base, dtype=np.float64)
    den = np.zeros_like(base, dtype=np.float64)
    for idx, (wi, ti) in enumerate(zip(w, trimmed)):
        if base_idx is not None and idx == base_idx:
            continue
        agree = (np.sign(ti) == elected_sign) & (ti != 0.0)
        num += np.where(agree, wi * ti, 0.0)
        den += np.where(agree, wi, 0.0)
    merged_delta = np.zeros_like(base, dtype=np.float64)
    if base_idx is None:
        np.divide(num, den, out=merged_delta, where=den > 0.0)
    else:
        non_base_w = float(1.0 - w[base_idx])
        np.divide(num * non_base_w, den, out=merged_delta, where=den > 0.0)
    return (base + merged_delta).astype(np.float32)


def svd_spectral_denoise(
    mat: np.ndarray,
    energy_keep: float = 0.99,
    use_gd: bool = False,
    min_rank: int = 1,
) -> Tuple[np.ndarray, dict]:
    """Closed-form SVD denoising preserving top singular modes (zero gradient steps)."""
    m64 = mat.astype(np.float64)
    u, s, vt = np.linalg.svd(m64, full_matrices=False)
    if use_gd:
        r_min, r_max = sorted(m64.shape)
        beta = r_min / r_max
        omega = 0.56 * (beta ** 3) - 0.95 * (beta ** 2) + 1.82 * beta + 1.43
        thr = omega * float(np.median(s))
        keep = int(np.sum(s >= thr))
        keep = max(keep, min(min_rank, len(s)))
    else:
        cum = np.cumsum(s * s) / max(float(np.sum(s * s)), 1e-18)
        keep = int(np.searchsorted(cum, energy_keep) + 1)
    # Softly damp discarded tail by 0.25 (rather than brutal zeroing) when preserving rank,
    # or hard-truncate under Gavish-Donoho.
    s_new = s.copy()
    if use_gd:
        s_new[keep:] = 0.0
    else:
        s_new[keep:] *= 0.0
    with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
        recon = (u * s_new) @ vt
    retained = float(np.sum(s_new * s_new) / max(float(np.sum(s * s)), 1e-18))
    return recon.astype(np.float32), {
        "orig_rank": int(len(s)),
        "kept_rank": int(keep),
        "energy_retained": round(retained, 6),
        "mode": "gavish_donoho" if use_gd else f"energy_{energy_keep}",
    }


def fuse_models_wsp(
    models: Sequence[MapleNnModel],
    weights: Sequence[float],
    method: str = "slerp_ties",
    ties_density: float = 0.70,
    denoise_top_layer: bool = True,
    denoise_cls_energy: float = 0.99,
    restore_head_norm: bool = True,
    basin_aware_head: bool = True,
    head_cos_threshold: float = 0.50,
    model_names: Optional[Sequence[str]] = None,
) -> Tuple[MapleNnModel, dict]:
    """Fuses N same-basin models directly in f32 weight space (zero gradient steps!).

    Supported methods:
      - "linear": weighted arithmetic mean.
      - "slerp_ties": pairwise SLERP on the top-2 aligned pair followed by TIES-Merging
                      sign-consensus integration with remaining models!
      - "ties": full N-way TIES-Merging around the weighted consensus center.

    Basin-Aware Head-Coherence Gate (`basin_aware_head=True`):
      Our weight-space audit proved that models fine-tuned from the same pretrained
      UniXcoder checkpoint share cos >= 0.994 across ALL transformer layers, YET often
      carry mutually orthogonal randomly-initialized classifier heads (cos ~= 0.00).
      Merging orthogonal heads destroys logit coordinates! When enabled, `cls_dense`
      and `cls_out` merge ONLY models whose head satisfies cos(cls_dense_i, cls_dense_0)
      > `head_cos_threshold` (while ALL same-basin transformer backbones still merge!).
    """
    assert len(models) >= 2 and len(models) == len(weights)
    w = np.asarray(weights, dtype=np.float64)
    w = w / np.sum(w)
    ref = models[0]
    cfg = ref.config

    def merge_array(arrs: Sequence[np.ndarray], allow_slerp: bool = True) -> np.ndarray:
        if method == "linear":
            return sum(wi * a.astype(np.float64) for wi, a in zip(w, arrs)).astype(np.float32)
        if method == "ties":
            return ties_merge_tensors(arrs, w, density=ties_density, base_idx=None)
        if method == "slerp_ties":
            if len(arrs) == 2 and allow_slerp:
                return slerp_tensor(arrs[0], arrs[1], float(w[1]))
            # Stage 1: SLERP along geodesic of models[0] and models[1]
            w01 = float(w[0] + w[1])
            t01 = float(w[1] / w01) if w01 > 0.0 else 0.5
            s01 = slerp_tensor(arrs[0], arrs[1], t01) if allow_slerp else (
                (w[0] / w01) * arrs[0].astype(np.float64) + (w[1] / w01) * arrs[1].astype(np.float64)
            ).astype(np.float32)
            # Stage 2: TIES sign-consensus combine geodesic midpoint s01 with remaining models!
            rem_arrs = [s01] + list(arrs[2:])
            rem_w = [w01] + [float(x) for x in w[2:]]
            return ties_merge_tensors(rem_arrs, rem_w, density=ties_density, base_idx=0)
        raise ValueError(f"unknown merge method: {method}")

    # Embeddings & LayerNorms
    word_emb = merge_array([m.word_embeddings for m in models], allow_slerp=False)
    pos_emb = sum(wi * m.position_embeddings.astype(np.float64) for wi, m in zip(w, models)).astype(np.float32)
    tt_emb = sum(wi * m.token_type_embeddings.astype(np.float64) for wi, m in zip(w, models)).astype(np.float32)
    emb_ln_w = sum(wi * m.emb_ln_w.astype(np.float64) for wi, m in zip(w, models)).astype(np.float32)
    emb_ln_b = sum(wi * m.emb_ln_b.astype(np.float64) for wi, m in zip(w, models)).astype(np.float32)

    layers_out: List[LayerF32] = []
    denoise_log = []
    for l_idx in range(cfg.num_layers):
        lfs = [m.layers_f32[l_idx] for m in models]
        wq = merge_array([lf.wq for lf in lfs])
        bq = sum(wi * lf.bq.astype(np.float64) for wi, lf in zip(w, lfs)).astype(np.float32)
        wk = merge_array([lf.wk for lf in lfs])
        bk = sum(wi * lf.bk.astype(np.float64) for wi, lf in zip(w, lfs)).astype(np.float32)
        wv = merge_array([lf.wv for lf in lfs])
        bv = sum(wi * lf.bv.astype(np.float64) for wi, lf in zip(w, lfs)).astype(np.float32)
        wo = merge_array([lf.wo for lf in lfs])
        bo = sum(wi * lf.bo.astype(np.float64) for wi, lf in zip(w, lfs)).astype(np.float32)
        attn_ln_w = sum(wi * lf.attn_ln_w.astype(np.float64) for wi, lf in zip(w, lfs)).astype(np.float32)
        attn_ln_b = sum(wi * lf.attn_ln_b.astype(np.float64) for wi, lf in zip(w, lfs)).astype(np.float32)
        ff1_w = merge_array([lf.ff1_w for lf in lfs])
        ff1_b = sum(wi * lf.ff1_b.astype(np.float64) for wi, lf in zip(w, lfs)).astype(np.float32)
        ff2_w = merge_array([lf.ff2_w for lf in lfs])
        ff2_b = sum(wi * lf.ff2_b.astype(np.float64) for wi, lf in zip(w, lfs)).astype(np.float32)
        ff_ln_w = sum(wi * lf.ff_ln_w.astype(np.float64) for wi, lf in zip(w, lfs)).astype(np.float32)
        ff_ln_b = sum(wi * lf.ff_ln_b.astype(np.float64) for wi, lf in zip(w, lfs)).astype(np.float32)

        if denoise_top_layer and l_idx == cfg.num_layers - 1:
            wo, info_wo = svd_spectral_denoise(wo, energy_keep=0.995, use_gd=False)
            ff2_w, info_ff2 = svd_spectral_denoise(ff2_w, energy_keep=0.995, use_gd=False)
            denoise_log.append({f"layer_{l_idx}_wo": info_wo, f"layer_{l_idx}_ff2": info_ff2})

        layers_out.append(
            LayerF32(
                wq=wq, bq=bq, wk=wk, bk=bk, wv=wv, bv=bv, wo=wo, bo=bo,
                attn_ln_w=attn_ln_w, attn_ln_b=attn_ln_b,
                ff1_w=ff1_w, ff1_b=ff1_b, ff2_w=ff2_w, ff2_b=ff2_b,
                ff_ln_w=ff_ln_w, ff_ln_b=ff_ln_b,
            )
        )

    # Basin-aware head-coherence gate: never average mutually orthogonal random heads!
    head_indices = [0]
    head_cos_log: Dict[str, float] = {}
    if basin_aware_head:
        for idx in range(1, len(models)):
            c_dense = cosine_sim(models[0].cls_dense_w, models[idx].cls_dense_w)
            lbl = model_names[idx] if model_names else f"m{idx}"
            head_cos_log[lbl] = round(c_dense, 4)
            if c_dense > head_cos_threshold:
                head_indices.append(idx)
    else:
        head_indices = list(range(len(models)))

    hw = np.asarray([w[i] for i in head_indices], dtype=np.float64)
    hw = hw / np.sum(hw)
    h_models = [models[i] for i in head_indices]

    def merge_head(arrs: Sequence[np.ndarray]) -> np.ndarray:
        if len(arrs) == 1:
            return arrs[0].astype(np.float32).copy()
        if method == "linear":
            return sum(wi * a.astype(np.float64) for wi, a in zip(hw, arrs)).astype(np.float32)
        if method == "ties":
            return ties_merge_tensors(arrs, hw, density=ties_density, base_idx=None)
        if method == "slerp_ties":
            if len(arrs) == 2:
                return slerp_tensor(arrs[0], arrs[1], float(hw[1]))
            w01 = float(hw[0] + hw[1])
            t01 = float(hw[1] / w01) if w01 > 0.0 else 0.5
            s01 = slerp_tensor(arrs[0], arrs[1], t01)
            return ties_merge_tensors([s01] + list(arrs[2:]), [w01] + [float(x) for x in hw[2:]], density=ties_density, base_idx=0)
        raise ValueError(f"unknown merge method: {method}")

    # Classification head (coherent subset only!)
    cls_dense_w = merge_head([m.cls_dense_w for m in h_models])
    cls_dense_b = sum(wi * m.cls_dense_b.astype(np.float64) for wi, m in zip(hw, h_models)).astype(np.float32)
    cls_out_w = merge_head([m.cls_out_w for m in h_models])
    cls_out_b = sum(wi * m.cls_out_b.astype(np.float64) for wi, m in zip(hw, h_models)).astype(np.float32)

    if denoise_cls_energy < 1.0:
        cls_dense_w, info_cls = svd_spectral_denoise(cls_dense_w, energy_keep=denoise_cls_energy, use_gd=False)
        denoise_log.append({"cls_dense_w": info_cls})

    # Exact softmax shift-invariant zero-mean centering of cls_out_w/b + variance-preserving norm restore!
    cls_out_w = (cls_out_w - np.mean(cls_out_w, axis=0, keepdims=True)).astype(np.float32)
    cls_out_b = (cls_out_b - np.mean(cls_out_b)).astype(np.float32)
    norm_restore_factor = 1.0
    if restore_head_norm and cfg.num_labels == 2 and len(h_models) >= 2:
        src_norms = [float(np.linalg.norm(decision_vector(m))) for m in h_models]
        target_norm = float(sum(wi * ni for wi, ni in zip(hw, src_norms)))
        cur_norm = float(np.linalg.norm((cls_out_w[1] - cls_out_w[0]).astype(np.float64)))
        if cur_norm > 1e-8:
            norm_restore_factor = float(np.clip(target_norm / cur_norm, 0.8, 1.5))
            cls_out_w = (cls_out_w * norm_restore_factor).astype(np.float32)
            cls_out_b = (cls_out_b * norm_restore_factor).astype(np.float32)

    merged = MapleNnModel(
        magic=MAGIC_V2,
        version=FORMAT_VERSION_V2,
        quant_type=QUANT_Q4_0_F32,
        config=cfg,
        vocab=ref.vocab,
        merges=ref.merges,
        raw_tokenizer_blob=ref.raw_tokenizer_blob,
        word_embeddings=word_emb,
        position_embeddings=pos_emb,
        token_type_embeddings=tt_emb,
        emb_ln_w=emb_ln_w,
        emb_ln_b=emb_ln_b,
        layers_f32=layers_out,
        cls_dense_w=cls_dense_w,
        cls_dense_b=cls_dense_b,
        cls_out_w=cls_out_w,
        cls_out_b=cls_out_b,
    )
    meta = {
        "method": method,
        "weights": [round(float(x), 4) for x in w],
        "ties_density": ties_density,
        "basin_aware_head": basin_aware_head,
        "head_indices_merged": head_indices,
        "head_cos_vs_anchor": head_cos_log,
        "head_norm_restore_factor": round(norm_restore_factor, 4),
        "denoise_log": denoise_log,
        "merged_w_dec_norm": round(float(np.linalg.norm(decision_vector(merged))), 4),
    }
    return merged, meta


def _clone_model(model: MapleNnModel, cls_out_w: Optional[np.ndarray] = None) -> MapleNnModel:
    """Returns a deep-copied MapleNnModel in f32 space without mutating the input."""
    layers_copy = [
        LayerF32(
            wq=lf.wq.copy(), bq=lf.bq.copy(),
            wk=lf.wk.copy(), bk=lf.bk.copy(),
            wv=lf.wv.copy(), bv=lf.bv.copy(),
            wo=lf.wo.copy(), bo=lf.bo.copy(),
            attn_ln_w=lf.attn_ln_w.copy(), attn_ln_b=lf.attn_ln_b.copy(),
            ff1_w=lf.ff1_w.copy(), ff1_b=lf.ff1_b.copy(),
            ff2_w=lf.ff2_w.copy(), ff2_b=lf.ff2_b.copy(),
            ff_ln_w=lf.ff_ln_w.copy(), ff_ln_b=lf.ff_ln_b.copy(),
        )
        for lf in (model.layers_f32 or [])
    ]
    return MapleNnModel(
        magic=MAGIC_V2,
        version=FORMAT_VERSION_V2,
        quant_type=model.quant_type,
        config=model.config,
        vocab=list(model.vocab),
        merges=list(model.merges),
        raw_tokenizer_blob=model.raw_tokenizer_blob,
        word_embeddings=model.word_embeddings.copy() if model.word_embeddings is not None else None,
        position_embeddings=model.position_embeddings.copy() if model.position_embeddings is not None else None,
        token_type_embeddings=model.token_type_embeddings.copy() if model.token_type_embeddings is not None else None,
        emb_ln_w=model.emb_ln_w.copy() if model.emb_ln_w is not None else None,
        emb_ln_b=model.emb_ln_b.copy() if model.emb_ln_b is not None else None,
        layers_f32=layers_copy,
        cls_dense_w=model.cls_dense_w.copy() if model.cls_dense_w is not None else None,
        cls_dense_b=model.cls_dense_b.copy() if model.cls_dense_b is not None else None,
        cls_out_w=(cls_out_w.copy() if cls_out_w is not None else model.cls_out_w.copy()),
        cls_out_b=model.cls_out_b.copy() if model.cls_out_b is not None else None,
    )


def default_synthetic_boilerplate_pairs() -> List[Tuple[str, str, str, str]]:
    """Purely synthetic boilerplate-only C pairs (ZERO benchmark data).

    Each tuple is (language, rule_id, code_a, code_b) where code_a and code_b share
    identical security semantics and differ ONLY in `#include` headers, comment style,
    whitespace/bracing, or variable-name style — spanning both safe and vulnerable cases.
    """
    return [
        # 1. Header-only variation (vuln buffer-overflow)
        (
            "c", "maple/buffer-overflow",
            "void copy_a(char *s) { char b[16]; >>> strcpy(b, s); }",
            "#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\nvoid copy_a(char *s) { char b[16]; >>> strcpy(b, s); }",
        ),
        # 2. Header-only variation (safe buffer-overflow)
        (
            "c", "maple/buffer-overflow",
            "void copy_b(const char *s) { char b[16]; >>> snprintf(b, sizeof(b), \"%s\", s); }",
            "#include <stdio.h>\n#include <stddef.h>\n#include <stdint.h>\nvoid copy_b(const char *s) { char b[16]; >>> snprintf(b, sizeof(b), \"%s\", s); }",
        ),
        # 3. Comment-style variation (safe null-deref)
        (
            "c", "maple/null-deref",
            "void set_a(int *p) { >>> if (p == NULL) return; *p = 1; }",
            "/* @brief Helper routine.\n * Checks argument before storing.\n */\nvoid set_a(int *p) {\n  // Guard pointer\n>>>   if (p == NULL) return;\n  *p = 1;\n}",
        ),
        # 4. Comment-style variation (vuln null-deref)
        (
            "c", "maple/null-deref",
            "void set_b(int n) { int *p = malloc(n); >>> *p = 1; }",
            "// Allocate integer storage\n/* NOTE: legacy entry point */\nvoid set_b(int n) {\n  int *p = malloc(n);\n>>>   *p = 1;\n}",
        ),
        # 5. Whitespace / bracing style variation (safe unchecked-return)
        (
            "c", "maple/unchecked-return",
            "int read_a(void){int x=0;>>>if(scanf(\"%d\",&x)!=1){return -1;}return x;}",
            "int read_a(void)\n{\n    int x = 0;\n>>>     if (scanf(\"%d\", &x) != 1)\n    {\n        return -1;\n    }\n    return x;\n}",
        ),
        # 6. Whitespace / bracing style variation (vuln unchecked-return)
        (
            "c", "maple/unchecked-return",
            "int read_b(void){int x=0;>>>scanf(\"%d\",&x);return x;}",
            "int read_b(void)\n{\n    int x = 0;\n>>>     scanf(\"%d\", &x);\n    return x;\n}",
        ),
        # 7. Variable-name style variation (safe bounded alloc)
        (
            "c", "maple/uncontrolled-allocation",
            "void alloc_a(size_t n) { >>> if (n > 0 && n <= 1024) { char *p = calloc(n, 1); free(p); } }",
            "void alloc_a(size_t item_count) { >>> if (item_count > 0 && item_count <= 1024) { char *buffer_ptr = calloc(item_count, 1); free(buffer_ptr); } }",
        ),
        # 8. Variable-name style variation (vuln int-overflow)
        (
            "c", "maple/int-overflow",
            "void alloc_b(const char *s) { int n = atoi(s); >>> char *p = malloc(n); }",
            "void alloc_b(const char *inputText) { int elemCount = atoi(inputText); >>> char *rawBuffer = malloc(elemCount); }",
        ),
        # 9. Combined header + comment + rename (vuln cmdi)
        (
            "c", "maple/cmdi",
            "void run_a(const char *c) { >>> system(c); }",
            "#include <stdlib.h>\n// Run command\nvoid run_a(const char *commandLine) {\n>>>   system(commandLine);\n}",
        ),
        # 10. Combined header + comment + rename (safe lifecycle)
        (
            "c", "maple/use-after-free",
            "void free_a(char *p) { if (p == NULL) return; >>> free(p); p = NULL; }",
            "#include <stdlib.h>\n/* Release buffer safely */\nvoid free_a(char *dataPtr) {\n  if (dataPtr == NULL) { return; }\n>>>   free(dataPtr);\n  dataPtr = NULL;\n}",
        ),
    ]


def compute_spurious_basis(
    model: MapleNnModel,
    pairs: Optional[Sequence[Tuple[str, str, str, str]]] = None,
    k: int = 4,
    max_seq_len: int = 128,
    quantize_activations: bool = True,
) -> Tuple[np.ndarray, dict]:
    """Extracts top-k orthonormal spurious directions U_k in `cls_dense` output space.

    Uses purely synthetic boilerplate-only pairs (identical semantics, varying only in
    headers/comments/whitespace/naming). Zero benchmark data is ever read!
    """
    active_pairs = list(pairs) if pairs is not None else default_synthetic_boilerplate_pairs()
    if not active_pairs:
        raise ValueError("at least one synthetic boilerplate pair is required")
    eff_max_seq = min(int(max_seq_len), int(model.config.max_seq_len))
    tok = BpeTokenizer(model.vocab, model.merges, model.config)
    diffs: List[np.ndarray] = []
    for lang, rule_id, code_a, code_b in active_pairs:
        pa = format_ast_sast_input(lang, rule_id, code_a)
        pb = format_ast_sast_input(lang, rule_id, code_b)
        ia = tok.encode(pa, max_seq_len=eff_max_seq)
        ib = tok.encode(pb, max_seq_len=eff_max_seq)
        _, _, ta = forward_tokens(model, ia, quantize_activations=quantize_activations, return_trace=True)
        _, _, tb = forward_tokens(model, ib, quantize_activations=quantize_activations, return_trace=True)
        assert ta is not None and tb is not None
        diffs.append((ta["cls_tanh"] - tb["cls_tanh"]).astype(np.float64))

    diff_mat = np.stack(diffs, axis=0)  # (m, H)
    _, s, vt = np.linalg.svd(diff_mat, full_matrices=False)
    nz = int(np.sum(s > 1e-12))
    k_eff = max(0, min(int(k), nz, int(model.config.hidden_size)))
    u_k = vt[:k_eff].T.copy() if k_eff > 0 else np.zeros((model.config.hidden_size, 0), dtype=np.float64)
    total_e = float(np.sum(s * s))
    exp_var = float(np.sum(s[:k_eff] * s[:k_eff]) / total_e) if total_e > 0.0 and k_eff > 0 else 0.0
    info = {
        "num_pairs": len(active_pairs),
        "requested_k": int(k),
        "effective_k": k_eff,
        "singular_values": [round(float(v), 6) for v in s[: max(k_eff, min(len(s), 6))]],
        "explained_variance_ratio": round(exp_var, 6),
        "zero_benchmark_data": True,
    }
    return u_k, info


def orthogonalize_spurious_directions(
    model: MapleNnModel,
    pairs: Optional[Sequence[Tuple[str, str, str, str]]] = None,
    k: int = 4,
    max_seq_len: int = 128,
    quantize_activations: bool = True,
    preserve_norm: bool = False,
) -> Tuple[MapleNnModel, dict]:
    """Zero-gradient null-space projection: W'_out = W_out (I - U_k U_k^T).

    Removes the top-k spurious boilerplate representation directions in `cls_dense`
    output space so `||W'_out U_k|| < 1e-5` without touching any benchmark data.
    """
    assert model.cls_out_w is not None
    u_k, basis_meta = compute_spurious_basis(
        model, pairs=pairs, k=k, max_seq_len=max_seq_len, quantize_activations=quantize_activations
    )
    w64 = model.cls_out_w.astype(np.float64)
    before_norm = float(np.linalg.norm(w64[1] - w64[0])) if w64.shape[0] >= 2 else float(np.linalg.norm(w64))
    if u_k.shape[1] > 0:
        proj_64 = w64 - (w64 @ u_k) @ u_k.T
    else:
        proj_64 = w64.copy()
    if preserve_norm and u_k.shape[1] > 0:
        cur_norm = float(np.linalg.norm(proj_64[1] - proj_64[0])) if proj_64.shape[0] >= 2 else float(np.linalg.norm(proj_64))
        if cur_norm > 1e-12:
            proj_64 = proj_64 * (before_norm / cur_norm)
    w_out_new = proj_64.astype(np.float32)
    after_norm = float(np.linalg.norm(w_out_new[1] - w_out_new[0])) if w_out_new.shape[0] >= 2 else float(np.linalg.norm(w_out_new))
    orth_err_f64 = float(np.linalg.norm(proj_64 @ u_k)) if u_k.shape[1] > 0 else 0.0
    orth_err_f32 = float(np.linalg.norm(w_out_new.astype(np.float64) @ u_k)) if u_k.shape[1] > 0 else 0.0
    meta = {
        **basis_meta,
        "preserve_norm": preserve_norm,
        "before_w_dec_norm": round(before_norm, 6),
        "after_w_dec_norm": round(after_norm, 6),
        "orthogonality_err_f64": orth_err_f64,
        "orthogonality_err_f32": orth_err_f32,
    }
    return _clone_model(model, cls_out_w=w_out_new), meta


def _is_ens22b_candidate(path: Path) -> bool:
    name = path.name.lower()
    if not name.endswith(".maplenn") or "wsp-merged" in name:
        return False
    return any(tag in name for tag in ("ens22b", "qwen14b", "qwen22b", "22b"))


def _existing_anchors_for_depth(num_layers: int, search_dir: Path) -> List[Tuple[str, Path]]:
    candidates: List[Tuple[str, str]]
    if num_layers == 4:
        candidates = [
            ("qwen7b-clean-4l", "sast-4l-qwen7b-clean-q4.maplenn"),
            ("qwen7b-full-4l", "sast-4l-qwen7b-q4.maplenn"),
            ("v3-4l", "sast-4l-v3-q4.maplenn"),
        ]
    elif num_layers == 12:
        candidates = [
            ("qwen7b-clean-12l-q4", "sast-12l-qwen7b-clean-q4.maplenn"),
            ("qwen7b-full-12l-q4", "sast-12l-qwen7b-q4.maplenn"),
            ("unixcoder-v2-12l-q8", "sast-unixcoder-v2-q8.maplenn"),
        ]
    else:
        candidates = []
    out: List[Tuple[str, Path]] = []
    for label, fname in candidates:
        p = search_dir / fname
        if p.exists():
            out.append((label, p))
    return out


def discover_ens22b_recipes(
    search_dir: str | Path,
    arch: str = "all",
    extra_paths: Optional[Sequence[str | Path]] = None,
) -> Dict[int, List[Tuple[str, Path]]]:
    """Discovers Ens22B (Qwen-14B + Qwen-7B) distilled 2L/4L/12L checkpoints and pairs
    them with existing basin-aligned anchors (putting Ens22B first as the merge anchor!).
    """
    sdir = Path(search_dir)
    wanted = {2, 4, 12} if arch == "all" else {int(arch.rstrip("lL"))}
    found_paths: List[Path] = []
    seen = set()
    if sdir.exists():
        for p in sorted(sdir.glob("*.maplenn")):
            if _is_ens22b_candidate(p):
                rp = p.resolve()
                if rp not in seen:
                    seen.add(rp)
                    found_paths.append(p)
    for ep in (extra_paths or []):
        p = Path(ep)
        if p.exists():
            rp = p.resolve()
            if rp not in seen:
                seen.add(rp)
                found_paths.append(p)

    by_depth: Dict[int, List[Tuple[str, Path]]] = {}
    for p in found_paths:
        m = read_maplenn(p, dequantize=False)
        depth = m.config.num_layers
        if depth not in wanted:
            continue
        by_depth.setdefault(depth, []).append((p.stem, p))

    recipes: Dict[int, List[Tuple[str, Path]]] = {}
    for depth, ens_items in sorted(by_depth.items()):
        seen_r = {p.resolve() for _, p in ens_items}
        anchors = [
            (lbl, p) for lbl, p in _existing_anchors_for_depth(depth, sdir) if p.resolve() not in seen_r
        ]
        recipes[depth] = ens_items + anchors
    return recipes


def run_ens22b_merge(
    search_dir: str | Path,
    arch: str = "all",
    out_dir: Optional[str | Path] = None,
    extra_paths: Optional[Sequence[str | Path]] = None,
    method: str = "slerp_ties",
    ties_density: float = 0.70,
    denoise: bool = True,
    norm_restore: bool = True,
    orthogonalize_spurious: bool = False,
    spurious_k: int = 4,
    dry_run: bool = False,
) -> dict:
    """Fuses upcoming Ens22B (2L/4L/12L) students with basin-aligned anchors via WSP."""
    sdir = Path(search_dir)
    odir = Path(out_dir) if out_dir is not None else sdir
    recipes = discover_ens22b_recipes(sdir, arch=arch, extra_paths=extra_paths)
    if not recipes:
        return {
            "status": "no_ens22b_models_found",
            "search_dir": str(sdir),
            "expected_patterns": ["*ens22b*.maplenn", "*qwen14b*.maplenn", "*qwen22b*.maplenn"],
            "depths_checked": [2, 4, 12] if arch == "all" else [int(arch.rstrip("lL"))],
            "fused": [],
        }

    fused_results = []
    for depth, items in recipes.items():
        names = [n for n, _ in items]
        paths = [str(p) for _, p in items]
        out_path = odir / f"sast-{depth}l-ens22b-wsp-merged-q4.maplenn"
        # Place primary weight mass on Ens22B anchor(s), keeping complementary diversity.
        if len(items) == 1:
            weights = [1.0]
        elif len(items) == 2:
            weights = [0.65, 0.35]
        elif len(items) == 3:
            weights = [0.55, 0.25, 0.20]
        else:
            rem = 0.45 / float(len(items) - 1)
            weights = [0.55] + [rem] * (len(items) - 1)

        entry = {
            "depth": depth,
            "models": names,
            "weights": [round(w, 4) for w in weights],
            "output": str(out_path),
            "dry_run": dry_run,
        }
        if dry_run:
            fused_results.append(entry)
            continue

        loaded = [read_maplenn(p, dequantize=True) for p in paths]
        if len(loaded) == 1:
            merged = _clone_model(loaded[0])
            merge_meta: dict = {"method": "single_model_passthrough", "weights": [1.0]}
        else:
            # Verify shared hidden/vocab compatibility before fusing.
            base_cfg = loaded[0].config
            compat = [
                (n, m) for n, m in zip(names, loaded)
                if m.config.hidden_size == base_cfg.hidden_size
                and m.config.num_layers == base_cfg.num_layers
                and m.config.vocab_size == base_cfg.vocab_size
                and m.config.num_labels == base_cfg.num_labels
            ]
            c_names = [n for n, _ in compat]
            c_models = [m for _, m in compat]
            c_weights = weights[: len(c_models)]
            if len(c_models) == 1:
                merged = _clone_model(c_models[0])
                merge_meta = {"method": "single_compatible_model", "weights": [1.0], "models": c_names}
            else:
                merged, merge_meta = fuse_models_wsp(
                    c_models, c_weights,
                    method=method,
                    ties_density=ties_density,
                    denoise_top_layer=denoise,
                    denoise_cls_energy=1.0 if not denoise else 0.99,
                    restore_head_norm=norm_restore,
                    basin_aware_head=True,
                    model_names=c_names,
                )
        if orthogonalize_spurious:
            merged, sp_meta = orthogonalize_spurious_directions(merged, k=spurious_k)
            merge_meta["spurious_orthogonalization"] = sp_meta

        # Sanity finite check on synthetic textbook probe (ZERO benchmark data).
        tok = BpeTokenizer(merged.vocab, merged.merges, merged.config)
        p_txt = format_ast_sast_input("c", "maple/null-deref", "void f(int *p) { >>> if (p == NULL) return; *p = 1; }")
        eff_seq = min(128, int(merged.config.max_seq_len))
        logits, probs, _ = forward_tokens(merged, tok.encode(p_txt, max_seq_len=eff_seq), quantize_activations=True)
        if not (np.all(np.isfinite(logits)) and np.all(np.isfinite(probs))):
            raise RuntimeError(f"non-finite output after Ens22B {depth}L merge!")

        sz = write_maplenn(out_path, merged, quant_type=QUANT_Q4_0_F32)
        entry["bytes"] = sz
        entry["meta"] = merge_meta
        fused_results.append(entry)

    return {
        "status": "ok",
        "search_dir": str(sdir),
        "fused": fused_results,
    }


def print_family_report(rep: dict) -> None:
    print(f"\n==================== {rep['family']} ({rep['num_layers']}L) ====================")
    print("Pairwise cos(cls_out w_dec):", rep["cls_out_w_dec_cosine"])
    print("Pairwise cos(cls_dense_w):  ", rep["cls_dense_cosine"])
    print("Pairwise cos(word_emb):     ", rep["word_embeddings_cosine"])
    print("Layer-wise mean weight cosine similarity:")
    for row in rep["layer_mean_cosine"]:
        pairs = "  ".join(f"{k}={v:.4f}" for k, v in row.items() if k != "layer")
        print(f"  L{row['layer']:02d}: {pairs}")
    print("cls_dense_w spectral stats:")
    for name, st in rep["cls_dense_spectra"].items():
        print(f"  {name:22s}: eff_rank={st['eff_rank']:6.2f} rank90={st['rank_90']:3d} rank99={st['rank_99']:3d} gd_keep={st['gd_keep_rank']:3d} s1={st['s1']:.3f} s5={st['s5']:.3f} s10={st['s10']:.3f} cond={st['cond_s1_smin']:.1f}")
    print("Layer effective ranks (wq / wk / wv / wo / ff1 / ff2) for primary model:")
    primary = rep["models"][0]
    for sp in rep["layer_effective_ranks"][primary]:
        print(f"  L{sp['layer']:02d}: wq={sp['wq']:5.1f} wk={sp['wk']:5.1f} wv={sp['wv']:5.1f} wo={sp['wo']:5.1f} ff1={sp['ff1']:6.1f} ff2={sp['ff2']:6.1f}")
    print("Top aligned vocab tokens (logit lens = cls_dense.T @ w_dec):")
    for name, ta in rep["token_alignments"].items():
        dv = ", ".join(f"{t}({s:+.2f})" for t, s in ta["logit_lens_vuln"][:8])
        ds = ", ".join(f"{t}({s:+.2f})" for t, s in ta["logit_lens_safe"][:8])
        print(f"  [{name}] ||w_dec||={ta['w_dec_norm']} b={ta['cls_out_bias']}")
        print(f"    VULN+: {dv}")
        print(f"    SAFE-: {ds}")


def main() -> None:
    parser = argparse.ArgumentParser(description="WSP Weight-Space Surgeon & TIES/SLERP Fuser")
    parser.add_argument("--mode", choices=("all", "inspect", "roundtrip", "fuse"), default="all")
    parser.add_argument("--method", choices=("slerp_ties", "ties", "linear"), default="slerp_ties")
    parser.add_argument("--ties-density", type=float, default=0.70)
    parser.add_argument("--no-denoise", action="store_true")
    parser.add_argument("--no-norm-restore", action="store_true")
    parser.add_argument("--no-basin-head", action="store_true")
    parser.add_argument("--anchor-12l-qwen", action="store_true", help="Order 12L models with qwen7b-clean first so the coherent 0.9966-aligned Qwen7B head pair merges.")
    parser.add_argument("--orthogonalize-spurious", action="store_true", help="Project cls_out_w onto the orthogonal complement of top-k synthetic boilerplate directions.")
    parser.add_argument("--spurious-k", type=int, default=4, help="Number of spurious boilerplate directions to project out (default: 4).")
    parser.add_argument("--spurious-input", default=None, help="Optional single .maplenn file for standalone --orthogonalize-spurious.")
    parser.add_argument("--spurious-output", default=None, help="Output path for standalone --orthogonalize-spurious.")
    parser.add_argument("--merge-ens22b", action="store_true", help="Discover and fuse upcoming Ens22B (Qwen-14B + Qwen-7B) 2L/4L/12L students with basin-aligned anchors.")
    parser.add_argument("--ens22b-dir", default=str(DEFAULT_MODELS_DIR), help="Directory to scan for Ens22B checkpoints and anchors.")
    parser.add_argument("--ens22b-out-dir", default=None, help="Optional output directory for merged Ens22B models (default: --ens22b-dir).")
    parser.add_argument("--ens22b-arch", choices=("all", "2l", "4l", "12l"), default="all")
    parser.add_argument("--ens22b-extra", nargs="*", default=[], help="Optional explicit Ens22B .maplenn paths.")
    parser.add_argument("--dry-run", action="store_true", help="Print discovered Ens22B merge recipes without writing files.")
    parser.add_argument("--out-4l", default=str(DEFAULT_MODELS_DIR / "sast-4l-wsp-merged-q4.maplenn"))
    parser.add_argument("--out-12l", default=str(DEFAULT_MODELS_DIR / "sast-12l-wsp-merged-q4.maplenn"))
    parser.add_argument("--report-json", default=str(WSP_DIR / "wsp_report.json"))
    args = parser.parse_args()

    out_report: dict = {}
    tmp_dir = WSP_DIR

    if args.merge_ens22b:
        print("=== WSP v2 Ens22B (Qwen-14B + Qwen-7B) Fusion Recipe ===")
        ens_rep = run_ens22b_merge(
            search_dir=args.ens22b_dir,
            arch=args.ens22b_arch,
            out_dir=args.ens22b_out_dir,
            extra_paths=args.ens22b_extra,
            method=args.method,
            ties_density=args.ties_density,
            denoise=not args.no_denoise,
            norm_restore=not args.no_norm_restore,
            orthogonalize_spurious=args.orthogonalize_spurious,
            spurious_k=args.spurious_k,
            dry_run=args.dry_run,
        )
        print(json.dumps(ens_rep, indent=2))
        Path(args.report_json).write_text(json.dumps(ens_rep, indent=2), encoding="utf-8")
        return

    if args.orthogonalize_spurious and args.spurious_input:
        in_p = Path(args.spurious_input)
        out_p = Path(args.spurious_output) if args.spurious_output else in_p.with_name(f"{in_p.stem}-orth.maplenn")
        print(f"=== Null-Space Spurious-Bias Orthogonalization (k={args.spurious_k}) ===")
        m_in = read_maplenn(in_p, dequantize=True)
        m_orth, sp_meta = orthogonalize_spurious_directions(m_in, k=args.spurious_k)
        sz = write_maplenn(out_p, m_orth, quant_type=QUANT_Q4_0_F32)
        sp_meta["input"] = str(in_p)
        sp_meta["output"] = str(out_p)
        sp_meta["bytes"] = sz
        print(json.dumps(sp_meta, indent=2))
        return

    if args.mode in ("all", "roundtrip"):
        print("=== Round-Trip Quantization Parity Check ===")
        rt_4l = verify_round_trip(MODELS_4L[0][1], "4l_q4", tmp_dir)
        rt_12l = verify_round_trip(MODELS_12L[0][1], "12l_q8", tmp_dir)
        out_report["roundtrip"] = [rt_4l, rt_12l]
        for r in (rt_4l, rt_12l):
            print(f"  {r['model']} ({r['quant_type']}): max_w_diff={r['max_weight_abs_diff']:.3e} max_logit_diff={r['max_logit_abs_diff']:.3e} max_prob_diff={r['max_prob_abs_diff']:.3e}")

    models_4l = None
    models_12l = None
    if args.mode in ("all", "inspect", "fuse"):
        rep_4l, models_4l = interpret_family("4L-unixcoder-student", MODELS_4L)
        print_family_report(rep_4l)
        out_report["family_4l"] = rep_4l

        rep_12l, models_12l = interpret_family("12L-unixcoder-full", MODELS_12L)
        print_family_report(rep_12l)
        out_report["family_12l"] = rep_12l

    if args.mode in ("all", "fuse"):
        assert models_4l is not None and models_12l is not None
        print("\n=== Zero-Gradient Weight-Space Fusion (MAPLENN2 Q4_0) ===")
        # Strictly unsupervised equal-family / Qwen-pair prior weights (zero benchmark peeking!):
        # 4L: [qwen7b-clean=0.45, qwen7b-full=0.35, v3=0.20]
        # 12L: [unixcoder-v2-q8=0.40, qwen7b-clean-12l-q4=0.35, qwen7b-full-12l-q4=0.25]
        # Rationale: v2/qwen7b-clean represent the cleanest teacher targets per family while
        # retaining complementary diversity from the full Qwen7B and v3 runs in the same basin.
        w4 = [0.55, 0.30, 0.15]
        merged_4l, meta_4l = fuse_models_wsp(
            models_4l, w4,
            method=args.method,
            ties_density=args.ties_density,
            denoise_top_layer=not args.no_denoise,
            denoise_cls_energy=1.0 if args.no_denoise else 0.99,
            restore_head_norm=not args.no_norm_restore,
            basin_aware_head=not args.no_basin_head,
            model_names=[n for n, _ in MODELS_4L],
        )
        if args.orthogonalize_spurious:
            merged_4l, sp_4l = orthogonalize_spurious_directions(merged_4l, k=args.spurious_k)
            meta_4l["spurious_orthogonalization"] = sp_4l
        sz_4l = write_maplenn(args.out_4l, merged_4l, quant_type=QUANT_Q4_0_F32)
        meta_4l["output"] = args.out_4l
        meta_4l["bytes"] = sz_4l
        print(f"  Wrote {args.out_4l} ({sz_4l / 1e6:.2f} MB) meta={meta_4l}")
        out_report["fusion_4l"] = meta_4l

        if args.anchor_12l_qwen:
            # Put the 0.9995-aligned Qwen7B-12L pair first so the basin-aware head gate
            # merges their coherent head while ALL 3 backbones (incl. v2-q8!) still fuse!
            m12_seq = [models_12l[1], models_12l[2], models_12l[0]]
            n12_seq = [MODELS_12L[1][0], MODELS_12L[2][0], MODELS_12L[0][0]]
            w12 = [0.45, 0.35, 0.20]
        else:
            m12_seq = models_12l
            n12_seq = [n for n, _ in MODELS_12L]
            w12 = [0.40, 0.35, 0.25]
        merged_12l, meta_12l = fuse_models_wsp(
            m12_seq, w12,
            method=args.method,
            ties_density=args.ties_density,
            denoise_top_layer=not args.no_denoise,
            denoise_cls_energy=1.0 if args.no_denoise else 0.99,
            restore_head_norm=not args.no_norm_restore,
            basin_aware_head=not args.no_basin_head,
            model_names=n12_seq,
        )
        if args.orthogonalize_spurious:
            merged_12l, sp_12l = orthogonalize_spurious_directions(merged_12l, k=args.spurious_k)
            meta_12l["spurious_orthogonalization"] = sp_12l
        sz_12l = write_maplenn(args.out_12l, merged_12l, quant_type=QUANT_Q4_0_F32)
        meta_12l["output"] = args.out_12l
        meta_12l["bytes"] = sz_12l
        print(f"  Wrote {args.out_12l} ({sz_12l / 1e6:.2f} MB) meta={meta_12l}")
        out_report["fusion_12l"] = meta_12l

    Path(args.report_json).write_text(json.dumps(out_report, indent=2), encoding="utf-8")
    print(f"\nSaved full JSON report to {args.report_json}")


if __name__ == "__main__":
    main()
