#!/usr/bin/env python3
"""WSP v2 Deliverable 1: Focus-Proximity Analytic Zero-Gradient SAST Transformer Compiler.

Directly synthesizes exact weight matrices for a compact 3-layer RoBERTa-compatible
MAPLENN2 (Q4_0_F32) Transformer (`H=64, L=3, A=4, FF=256, num_labels=2`, ~3.46 MB)
using only the BPE vocabulary from an existing Maple model — with ZERO gradient descent,
ZERO training loop, and ZERO benchmark data.

Architecture: Antisymmetric Orthogonal Residual Stream in R^64
---------------------------------------------------------------
Every vector satisfies x[d + 32] = -x[d] for d in 0..31:
  - Exact zero mean identically across LayerNorms (eliminates cross-talk).
  - Block 0 (0..31) and Block 1 (32..63) share equal Q4_0_F32 scales, allowing
    integer-aligned orthogonal vectors to quantize with minimal/zero error.

2D Sinusoidal Focus-Line Proximity Encoding (constant L2 norm cos^2 + sin^2 = 1):
  position_embeddings encode (cos(w * t), sin(w * t)) with w = pi / 280 so the chord
  distance |p_j - p_f| = 2 * |sin(w * (j - f) / 2)| is strictly monotonic over all
  j, f in 0..255 with zero wraparound.

Layer 1 (4 heads, head_dim=16):
  - H0: Claim-header gatherer (t in 1..12 -> ch 6..13, incl. CWE-252 unchecked_return)
  - H1: Focus-marker position broadcaster (all tokens attend `>>>` -> FOC_COS, FOC_SIN,
        HAS_FOCUS in ch 25..27)
  - FFN: 16 paired GELU neurons computing 4-angle rotated L1 chord distance from `>>>`
         with an 18-token deadzone -> CH_PROX_FAR (ch 28):
           ~0.00 for |Δpos| <= 18 tokens (adjacent to `>>>`)
           rises steeply for |Δpos| > 18 tokens (distant guards 12 lines away)
           0.00 everywhere when no `>>>` marker exists (graceful global fallback)

Layer 2 (4 heads, head_dim=16 — Focus-Proximity Weighted Guard Detectors):
  - H0: Proximity-weighted NULL-guard detector -> ch 25 (REG_NULL_GUARD)
  - H1: Proximity-weighted bounded-API detector -> ch 26 (REG_BOUNDED_API)
  - H2: Proximity-weighted early-exit / error-check detector -> ch 27 (REG_EARLY_EXIT)
  - H3: Proximity-weighted branch / comparison detector -> ch 29 (REG_IF_CMP)

Layer 3 (4 heads, head_dim=16 — Lifecycle & Sink Detectors + Conjunction Gates):
  - H0: Proximity-weighted sanitizer / lifecycle detector -> ch 30 (REG_CLEAN_LIFE)
  - H1: Global critical-sink detector (never blind to strcpy/system) -> ch 31
  - H2: Proximity-weighted secondary-sink detector (scanf/malloc/atoi/weak-crypto) -> ch 4
  - H3: Proximity-weighted critical-sink detector -> ch 5
  - FFN: 15 saturated paired GELU conjunction gates -> empty [CLS] slots (14..24, 2, 3, 28, 13?)
"""

from __future__ import annotations

import argparse
import math
from pathlib import Path
import time
from typing import Dict, List, Sequence, Tuple

import numpy as np

from maplenn_io import (
    BpeTokenizer,
    FORMAT_VERSION_V2,
    LayerF32,
    MAGIC_V2,
    MapleNnModel,
    ModelConfig,
    QUANT_Q4_0_F32,
    format_ast_sast_input,
    forward_tokens,
    read_tokenizer_only,
    write_maplenn,
)

# ---------------------------------------------------------------------------
# Orthogonal Channel Map (d in 0..31; exact negative twin at d + 32)
# ---------------------------------------------------------------------------
HALF_H = 32
HIDDEN = 64
NUM_LAYERS = 3
NUM_HEADS = 4
HEAD_DIM = 16
INTERMEDIATE = 256
NUM_LABELS = 2

CH_ANCHOR = 0          # Constant +ANCHOR bias carrier (zero-mean stabilized)
CH_IS_CLS = 1          # 1 at token position t == 0
CH_POS_CLAIM = 2       # 1 at claim header positions t in 1..12
CH_TOK_FOCUS = 3       # 1 on ">>>" focus marker token
CH_POS_COS = 4         # 1.5 * cos(w * t) in L1; reused by [CLS] REG_OTHER_SINK in L3
CH_POS_SIN = 5         # 1.5 * sin(w * t) in L1; reused by [CLS] REG_CRIT_SINK_NEAR in L3

# Claim subspace (positions 1..12 gathered by L1-H0 into [CLS])
CH_CLM_NUMERIC = 6     # wrong-return-check (CWE-253) / int-overflow / div-by-zero / uninit
CH_CLM_BOUNDS = 7      # memory_bounds / buffer-overflow / oob-read
CH_CLM_NULL = 8        # null_deref
CH_CLM_LIFECYCLE = 9   # memory_lifecycle / use-after-free / double-free / leak
CH_CLM_RESOURCE = 10   # resource_conc / uncontrolled-alloc / recursion / exhaustion / race
CH_CLM_INJECTION = 11  # sqli / xss / path_traversal / cmdi / deser / ssrf
CH_CLM_CRYPTO = 12     # crypto_auth / weak-crypto / hardcoded secret
CH_CLM_UNCHECKED = 13  # unchecked_return (Rule 77, CWE-252)

# Input lexical subspaces (on non-[CLS] tokens; reused as gate-output slots on [CLS] in L3 FFN)
CH_G_IF_CMP = 14
CH_G_NULL_SYM = 15
CH_G_EARLY_EXIT = 16
CH_G_BOUNDED_API = 17
CH_G_SANITIZE = 18
CH_G_LIFECYCLE = 19

CH_S_UNBOUNDED_BUF = 20
CH_S_MEM_SCAN = 21
CH_S_DANGEROUS_EXEC = 22
CH_S_ALLOC_CONV = 23
CH_S_WEAK_CRYPTO = 24

# L1 focus-broadcast channels (consumed by L1 FFN, then 25..27 reused for L2 [CLS] registers)
CH_FOC_COS = 25
CH_FOC_SIN = 26
CH_HAS_FOCUS = 27
CH_PROX_FAR = 28       # Radial chord distance beyond 18-token deadzone (0 near, >0 far)

# Gathered existence / proximity-weighted registers in [CLS]
CH_REG_NULL_GUARD = 25       # L2-H0 (proximity-weighted)
CH_REG_BOUNDED_API = 26      # L2-H1 (proximity-weighted)
CH_REG_EARLY_EXIT = 27       # L2-H2 (proximity-weighted)
CH_REG_IF_CMP = 29           # L2-H3 (proximity-weighted)
CH_REG_CLEAN_LIFE = 30       # L3-H0 (proximity-weighted)
CH_REG_CRIT_SINK = 31        # L3-H1 (global: never blind to critical sinks)
CH_REG_OTHER_SINK = 4        # L3-H2 (proximity-weighted; reuses dead CH_POS_COS slot)
CH_REG_CRIT_SINK_NEAR = 5    # L3-H3 (proximity-weighted; reuses dead CH_POS_SIN slot)

# Extra gate output slots on [CLS] after L3 attention finishes reading them
# (11 lexical channels 14..24 + 3 dead meta channels 2, 3, 28 = 14 disjoint slots;
# baseline_tp_prior lives directly in cls_out_b so zero claim channels are ever touched!)
GATE_OUTPUT_SLOTS = [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 2, 3, 28]

BASELINE_TP_LOGIT_DELTA = 1.50

ANCHOR_VAL = 6.0
CLAIM_ZONE_RANGE = (1, 13)   # t in [1..12] covers [CLAIM:<family>]
POS_OMEGA = math.pi / 280.0  # Strictly monotonic chord distance over t in 0..255
POS_AMP = 1.5                # Constant norm sqrt(cos^2 + sin^2) = 1.5
PROX_DEADZONE_CHORD = 0.13   # ~12..18 tokens effective cliff after emb/L1 LayerNorm scaling
PROX_CAP_CHORD = 0.40        # Smoothly caps past ~36 tokens to keep LayerNorm std stable
PROX_KEY_PENALTY = -10.0     # Logit penalty per unit CH_PROX_FAR in guard/local attention heads

# Lexicon definitions (pure language-spec keywords/operators; zero benchmark data!)
CLAIM_LEXICON: Dict[int, Sequence[str]] = {
    CH_CLM_NUMERIC: (
        "numeric", "state", "wrong", "int", "overflow", "div",
        "uninitialized", "format", "assertion", "type",
    ),
    CH_CLM_BOUNDS: (
        "bounds", "buffer", "oob", "stack", "heap", "nul", "memory",
    ),
    CH_CLM_NULL: ("null", "deref"),
    CH_CLM_LIFECYCLE: (
        "lifecycle", "uaf", "after", "double", "free", "leak", "invalid",
    ),
    CH_CLM_RESOURCE: (
        "resource", "conc", "race", "lock", "toctou", "recursion",
        "exhaustion", "redos", "alloc", "uncontrolled",
    ),
    CH_CLM_INJECTION: (
        "sq", "li", "sqli", "xss", "path", "traversal", "cmdi", "cmd",
        "exec", "deser", "xxe", "ssrf", "redirect", "ldap", "ssti",
    ),
    CH_CLM_CRYPTO: (
        "crypto", "auth", "weak", "cipher", "secret", "password", "hardcoded",
    ),
    CH_CLM_UNCHECKED: (
        "unchecked", "return",
    ),
}

# "memory" appears in both memory_bounds and memory_lifecycle; give it lower weight so
# "bounds" / "lifecycle" cleanly separate the two claims.
CLAIM_SHARED_LOW_WEIGHT = {"memory"}

LEXICAL_FEATURES: Dict[int, Sequence[str]] = {
    CH_TOK_FOCUS: (">>>",),
    CH_G_IF_CMP: (
        "if", "switch", "case", "assert", "require",
        "==", "!=", "<=", ">=",
    ),
    CH_G_NULL_SYM: ("NULL", "nullptr", "null", "None", "nil"),
    CH_G_EARLY_EXIT: (
        "return", "break", "goto", "exit", "abort", "continue",
        "errno", "EXIT", "FAILURE", "perror", "stderr", "EOF",
    ),
    CH_G_BOUNDED_API: (
        "sizeof", "strncpy", "snprintf", "strncat", "fgets", "calloc",
        "strlcpy", "strlcat", "vsnprintf", "strnlen", "strn",
        "SIZE", "MAX", "capacity", "limit", "bound", "bounds", "length",
    ),
    CH_G_SANITIZE: (
        "isdigit", "isalpha", "isalnum", "isspace", "isxdigit",
        "validate", "sanitize", "escape", "encode", "safe",
        "check", "verify", "clean", "param", "prepare", "prepared", "placeholder",
    ),
    CH_G_LIFECYCLE: (
        "fclose", "close", "memset", "bzero", "cleanup", "release",
        "destroy", "free", "clear",
    ),
    CH_S_UNBOUNDED_BUF: (
        "strcpy", "strcat", "sprintf", "gets", "vsprintf",
        "stpcpy", "wcscpy", "alloca",
    ),
    CH_S_MEM_SCAN: ("memcpy", "memmove", "scanf", "sscanf", "fscanf"),
    CH_S_DANGEROUS_EXEC: (
        "system", "popen", "eval", "exec", "execve", "execl", "execlp",
        "execvp", "fork", "subprocess", "pickle",
    ),
    CH_S_ALLOC_CONV: ("malloc", "realloc", "atoi", "atol", "atoll"),
    CH_S_WEAK_CRYPTO: ("md5", "sha1", "DES", "RC4", "ECB", "rand", "srand", "mktemp", "tmpnam"),
}

# Exact normalized term scales calibrated analytically from LayerNorm geometry:
#   active claim channel ~= 2.15 -> C_CLM = 0.465 => 1.00
#   active L2 register   ~= 1.18 -> C_L2  = 0.850 => 1.00
#   active L3 register   ~= 1.35 -> C_L3  = 0.740 => 1.00
C_CLM = 0.465
C_L2 = 0.850
C_L3 = 0.740

CONJUNCTION_GATES: List[Tuple[str, List[Tuple[int, float]], float, float, int, float]] = [
    # 1. CWE-253 wrong-return-check / numeric_state guarded near >>> by branch + early exit
    (
        "numeric_guarded_exit",
        [(CH_CLM_NUMERIC, C_CLM), (CH_REG_IF_CMP, C_L2), (CH_REG_EARLY_EXIT, C_L2), (CH_REG_CRIT_SINK, -1.5 * C_L3)],
        2.45, 6.0, GATE_OUTPUT_SLOTS[0], -2.8,
    ),
    # 2. CWE-253 numeric_state with adjacent bounded API (no critical sink)
    (
        "numeric_bounded_api",
        [(CH_CLM_NUMERIC, C_CLM), (CH_REG_BOUNDED_API, C_L2), (CH_REG_CRIT_SINK, -1.5 * C_L3)],
        1.50, 6.0, GATE_OUTPUT_SLOTS[1], -1.9,
    ),
    # 3. CWE-252 unchecked_return guarded near >>> by branch + early exit
    (
        "unchecked_return_checked_exit",
        [(CH_CLM_UNCHECKED, C_CLM), (CH_REG_IF_CMP, C_L2), (CH_REG_EARLY_EXIT, C_L2), (CH_REG_CRIT_SINK, -1.5 * C_L3)],
        2.45, 6.0, GATE_OUTPUT_SLOTS[2], -3.0,
    ),
    # 4. CWE-252 unchecked_return guarded near >>> by branch + NULL check (e.g. if (fgets(...) == NULL))
    (
        "unchecked_return_null_checked",
        [(CH_CLM_UNCHECKED, C_CLM), (CH_REG_IF_CMP, C_L2), (CH_REG_NULL_GUARD, C_L2), (CH_REG_CRIT_SINK, -1.5 * C_L3)],
        2.45, 6.0, GATE_OUTPUT_SLOTS[3], -2.6,
    ),
    # 5. Memory bounds with adjacent bounded API and NO unbounded sink
    (
        "bounds_safe_api_only",
        [(CH_CLM_BOUNDS, C_CLM), (CH_REG_BOUNDED_API, C_L2), (CH_REG_CRIT_SINK, -1.8 * C_L3)],
        1.50, 6.0, GATE_OUTPUT_SLOTS[4], -3.3,
    ),
    # 6. Memory bounds WITH critical unbounded sink (global keep)
    (
        "bounds_unbounded_sink",
        [(CH_CLM_BOUNDS, C_CLM), (CH_REG_CRIT_SINK, C_L3)],
        1.50, 6.0, GATE_OUTPUT_SLOTS[5], +2.8,
    ),
    # 7. Null-deref with adjacent NULL check AND branch check near >>>
    (
        "null_checked_branch",
        [(CH_CLM_NULL, C_CLM), (CH_REG_NULL_GUARD, C_L2), (CH_REG_IF_CMP, C_L2)],
        2.45, 6.0, GATE_OUTPUT_SLOTS[6], -3.5,
    ),
    # 8. Memory lifecycle with adjacent NULL guard + early exit + cleanup
    (
        "lifecycle_guarded_exit",
        [(CH_CLM_LIFECYCLE, C_CLM), (CH_REG_NULL_GUARD, C_L2), (CH_REG_EARLY_EXIT, C_L2), (CH_REG_CLEAN_LIFE, C_L3)],
        3.40, 6.0, GATE_OUTPUT_SLOTS[7], -2.7,
    ),
    # 9. Resource / uncontrolled-alloc with adjacent bounded API AND branch check
    (
        "resource_bounded_check",
        [(CH_CLM_RESOURCE, C_CLM), (CH_REG_BOUNDED_API, C_L2), (CH_REG_IF_CMP, C_L2), (CH_REG_CRIT_SINK, -1.5 * C_L3)],
        2.45, 6.0, GATE_OUTPUT_SLOTS[8], -2.9,
    ),
    # 10. Injection with adjacent sanitizer/validator and NO dangerous exec sink
    (
        "injection_sanitized",
        [(CH_CLM_INJECTION, C_CLM), (CH_REG_CLEAN_LIFE, C_L3), (CH_REG_CRIT_SINK, -1.8 * C_L3)],
        1.50, 6.0, GATE_OUTPUT_SLOTS[9], -2.5,
    ),
    # 11. Universal critical unbounded/exec sink near >>> (strong TP keep)
    (
        "critical_sink_near_keep",
        [(CH_REG_CRIT_SINK_NEAR, C_L3)],
        0.55, 6.0, GATE_OUTPUT_SLOTS[10], +2.5,
    ),
    # 12. Global critical sink safety net (prevent over-filtering even if slightly outside 18 tokens)
    (
        "critical_sink_global_keep",
        [(CH_REG_CRIT_SINK, C_L3)],
        0.55, 6.0, GATE_OUTPUT_SLOTS[11], +1.4,
    ),
    # 13. Secondary sink (scanf/sscanf/memcpy/malloc/realloc/atoi/weak-crypto) near >>> without guard
    (
        "other_sink_unchecked",
        [
            (CH_REG_OTHER_SINK, C_L3),
            (CH_REG_BOUNDED_API, -0.9 * C_L2),
            (CH_REG_NULL_GUARD, -0.9 * C_L2),
            (CH_REG_IF_CMP, -0.55 * C_L2),
            (CH_REG_EARLY_EXIT, -0.55 * C_L2),
        ],
        0.55, 6.0, GATE_OUTPUT_SLOTS[12], +1.5,
    ),
    # 14. Multi-guard safe pattern near >>> (NULL + branch + early exit, zero critical sink)
    (
        "multi_guard_safe_prior",
        [(CH_REG_NULL_GUARD, C_L2), (CH_REG_IF_CMP, C_L2), (CH_REG_EARLY_EXIT, C_L2), (CH_REG_CRIT_SINK, -1.8 * C_L3)],
        2.45, 6.0, GATE_OUTPUT_SLOTS[13], -1.5,
    ),
]


def _sym_vec(half32: np.ndarray) -> np.ndarray:
    out = np.zeros(HIDDEN, dtype=np.float32)
    out[:HALF_H] = half32
    out[HALF_H:] = -half32
    return out


def _sym_row(weights_dict: Dict[int, float]) -> np.ndarray:
    row = np.zeros(HIDDEN, dtype=np.float32)
    for ch, w in weights_dict.items():
        assert 0 <= ch < HALF_H
        row[ch] = 0.5 * w
        row[ch + HALF_H] = -0.5 * w
    return row


def _collect_token_ids(vocab: List[str], words: Sequence[str]) -> List[int]:
    vocab_map = {t: i for i, t in enumerate(vocab)}
    ids: List[int] = []
    seen = set()
    for w in words:
        for variant in (w, "\u0120" + w):
            tid = vocab_map.get(variant)
            if tid is not None and tid not in seen:
                seen.add(tid)
                ids.append(tid)
    return ids


def _make_claim_head(
    wq: np.ndarray,
    wk: np.ndarray,
    wv: np.ndarray,
    wo: np.ndarray,
    head_idx: int,
    out_gain: float,
) -> None:
    """L1-H0: gather active claim family channels (6..13) from t in 1..12 into [CLS]."""
    base = head_idx * HEAD_DIM
    claim_channels = list(range(CH_CLM_NUMERIC, CH_CLM_UNCHECKED + 1))
    wq[base + 0] = _sym_row({CH_IS_CLS: 6.0})
    wq[base + 1] = _sym_row({CH_IS_CLS: 6.0})
    wk[base + 0] = _sym_row({CH_POS_CLAIM: 5.0})
    wk[base + 1] = _sym_row({ch: 4.0 for ch in claim_channels})
    for k, ch in enumerate(claim_channels):
        wv[base + 2 + k] = _sym_row({ch: 1.0})
        wo[ch, base + 2 + k] = out_gain
        wo[ch + HALF_H, base + 2 + k] = -out_gain


def _make_focus_broadcast_head(
    wq: np.ndarray,
    wk: np.ndarray,
    wv: np.ndarray,
    wo: np.ndarray,
    head_idx: int,
    out_gain: float,
) -> None:
    """L1-H1: broadcast the `>>>` focus marker's 2D sinusoidal position to EVERY token.

    All tokens emit Q = +8 * ANCHOR; only `>>>` tokens outside the claim zone emit K = +10.
    Value copies (CH_POS_COS, CH_POS_SIN, 1.5) -> (CH_FOC_COS, CH_FOC_SIN, CH_HAS_FOCUS).
    When no `>>>` marker appears in the prompt, softmax is uniform over zero-value tokens
    yielding CH_HAS_FOCUS == 0.0 -> L1 FFN keeps CH_PROX_FAR == 0.0 everywhere.
    """
    # All non-[CLS] tokens emit Q = +12 to attend `>>>`; [CLS] emits Q = -8 so it attends
    # claim-zone tokens (where POS_COS/POS_SIN/TOK_FOCUS == 0) keeping ch 25..27 == 0 on [CLS]!
    base = head_idx * HEAD_DIM
    wq[base + 0] = _sym_row({CH_ANCHOR: 2.0, CH_IS_CLS: -10.0})
    wk[base + 0] = _sym_row({CH_TOK_FOCUS: 10.0, CH_POS_CLAIM: -6.0})
    wv[base + 0] = _sym_row({CH_POS_COS: 1.0})
    wv[base + 1] = _sym_row({CH_POS_SIN: 1.0})
    wv[base + 2] = _sym_row({CH_TOK_FOCUS: 1.0})
    wo[CH_FOC_COS, base + 0] = out_gain
    wo[CH_FOC_COS + HALF_H, base + 0] = -out_gain
    wo[CH_FOC_SIN, base + 1] = out_gain
    wo[CH_FOC_SIN + HALF_H, base + 1] = -out_gain
    wo[CH_HAS_FOCUS, base + 2] = out_gain
    wo[CH_HAS_FOCUS + HALF_H, base + 2] = -out_gain


def _make_existence_head(
    wq: np.ndarray,
    wk: np.ndarray,
    wv: np.ndarray,
    wo: np.ndarray,
    head_idx: int,
    query_scale: float,
    key_channels: Dict[int, float],
    out_reg_ch: int,
    out_gain: float,
    ignore_claim_zone: bool = True,
    use_focus_proximity: bool = False,
    prox_penalty: float = PROX_KEY_PENALTY,
) -> None:
    """Differentiable EXISTS(predicate) attention head with optional Focus-Line Proximity gating.

    When `use_focus_proximity=True`, tokens beyond |Δpos| > 18 tokens carry CH_PROX_FAR > 0,
    so K[head, 2] = prox_penalty * CH_PROX_FAR steeply suppresses distant guards (ratio > 1000:1
    at |Δpos| >= 40) while leaving adjacent guards (|Δpos| <= 18) untouched at ~1.0!
    """
    base = head_idx * HEAD_DIM
    wq[base + 0] = _sym_row({CH_IS_CLS: query_scale})
    wk[base + 0] = _sym_row(key_channels)
    if ignore_claim_zone:
        wq[base + 1] = _sym_row({CH_IS_CLS: query_scale})
        wk[base + 1] = _sym_row({CH_POS_CLAIM: -6.0})
    if use_focus_proximity:
        wq[base + 2] = _sym_row({CH_IS_CLS: query_scale})
        wk[base + 2] = _sym_row({CH_PROX_FAR: prox_penalty})
    v_spec = {ch: 1.0 / max(abs(w), 1e-6) for ch, w in key_channels.items()}
    wv[base + 0] = _sym_row(v_spec)
    wo[out_reg_ch, base + 0] = out_gain
    wo[out_reg_ch + HALF_H, base + 0] = -out_gain


def _program_proximity_ffn(l1: LayerF32) -> None:
    """Programs 16 paired GELU neurons in L1 FFN to compute 4-angle rotated L1 chord distance.

    For each projection axis (c, s) in {(1,0), (0,1), (1/sqrt2, 1/sqrt2), (1/sqrt2, -1/sqrt2)}:
      d = c * (POS_COS - FOC_COS) + s * (POS_SIN - FOC_SIN)
    Across all 8 signed projections (+/- d), max_k(proj_k) lies in [0.924, 1.000] of the
    exact sinusoidal chord distance 2 * POS_AMP * |sin(w * (j - f) / 2)|.
    Each projection passes through a deadzoned, capped GELU pair gated by HAS_FOCUS so:
      - No `>>>` marker (HAS_FOCUS == 0): CH_PROX_FAR == 0.00 everywhere.
      - |Δpos| <= 18 tokens: CH_PROX_FAR ~= 0.00.
      - |Δpos| >= 40 tokens: CH_PROX_FAR saturates near ~1.3..1.6.
    """
    inv_s2 = 1.0 / math.sqrt(2.0)
    dirs = [
        (1.0, 0.0), (-1.0, 0.0),
        (0.0, 1.0), (0.0, -1.0),
        (inv_s2, inv_s2), (-inv_s2, -inv_s2),
        (inv_s2, -inv_s2), (-inv_s2, inv_s2),
    ]
    # Scale factors matching LayerNorm output amplitude of POS_COS/SIN (~1.25*POS_AMP) and FOC_COS/SIN
    # (computed directly from the L1-H1 output geometry: POS_AMP * LN_gamma ~= 1.35 * 1.0 = 1.35).
    g_slope = 8.0
    deadzone = POS_AMP * PROX_DEADZONE_CHORD  # ~0.30 in embedding units
    cap_pt = POS_AMP * PROX_CAP_CHORD         # ~0.75 in embedding units
    # Bias shift gated by CH_HAS_FOCUS (active ~= 1.5, inactive ~= 0.0):
    #   has_focus = 1.5 -> +2.5 * 1.5 - 3.75 = 0.0 (gate open!)
    #   has_focus = 0.0 -> -3.75 (gate strictly closed!)
    focus_gate_w = 2.5
    focus_gate_b = -3.75
    amp = 0.85 / (g_slope * (cap_pt - deadzone))

    neuron = 0
    for c, s in dirs:
        base_spec = {
            CH_POS_COS: g_slope * c,
            CH_FOC_COS: -g_slope * c,
            CH_POS_SIN: g_slope * s,
            CH_FOC_SIN: -g_slope * s,
            CH_HAS_FOCUS: g_slope * focus_gate_w,
        }
        # On-neuron: activates when projection exceeds deadzone (|Δpos| > 18) AND focus exists
        l1.ff1_w[neuron] = _sym_row(base_spec)
        l1.ff1_b[neuron] = g_slope * (focus_gate_b - deadzone)
        l1.ff2_w[CH_PROX_FAR, neuron] = amp
        l1.ff2_w[CH_PROX_FAR + HALF_H, neuron] = -amp
        neuron += 1
        # Saturation-cap neuron: flattens slope past cap_pt so far tokens stay LayerNorm-stable
        l1.ff1_w[neuron] = _sym_row(base_spec)
        l1.ff1_b[neuron] = g_slope * (focus_gate_b - cap_pt)
        l1.ff2_w[CH_PROX_FAR, neuron] = -amp
        l1.ff2_w[CH_PROX_FAR + HALF_H, neuron] = amp
        neuron += 1
    assert neuron <= INTERMEDIATE


def _make_empty_layer() -> LayerF32:
    z_hh = np.zeros((HIDDEN, HIDDEN), dtype=np.float32)
    z_h = np.zeros(HIDDEN, dtype=np.float32)
    z_ih = np.zeros((INTERMEDIATE, HIDDEN), dtype=np.float32)
    z_hi = np.zeros((HIDDEN, INTERMEDIATE), dtype=np.float32)
    z_i = np.zeros(INTERMEDIATE, dtype=np.float32)
    ones_h = np.ones(HIDDEN, dtype=np.float32)
    return LayerF32(
        wq=z_hh.copy(), bq=z_h.copy(),
        wk=z_hh.copy(), bk=z_h.copy(),
        wv=z_hh.copy(), bv=z_h.copy(),
        wo=z_hh.copy(), bo=z_h.copy(),
        attn_ln_w=ones_h.copy(), attn_ln_b=z_h.copy(),
        ff1_w=z_ih.copy(), ff1_b=z_i.copy(),
        ff2_w=z_hi.copy(), ff2_b=z_h.copy(),
        ff_ln_w=ones_h.copy(), ff_ln_b=z_h.copy(),
    )


def build_analytic_sast_model(vocab_source_path: str | Path) -> Tuple[MapleNnModel, dict]:
    """Compiles the WSP v2 Focus-Proximity zero-gradient SAST Transformer."""
    src_cfg, vocab, merges, tok_blob = read_tokenizer_only(vocab_source_path)
    cfg = ModelConfig(
        vocab_size=len(vocab),
        max_pos=src_cfg.max_pos,
        hidden_size=HIDDEN,
        num_layers=NUM_LAYERS,
        num_heads=NUM_HEADS,
        intermediate_size=INTERMEDIATE,
        num_labels=NUM_LABELS,
        padding_idx=src_cfg.padding_idx,
        bos_id=src_cfg.bos_id,
        eos_id=src_cfg.eos_id,
        unk_id=src_cfg.unk_id,
        layer_norm_eps=1e-5,
    )
    cfg.validate()

    # 1. Word embeddings: sparse exact orthogonal indicators in [0..31], negated in [32..63].
    word_half = np.zeros((cfg.vocab_size, HALF_H), dtype=np.float32)
    lexicon_stats: Dict[str, int] = {}
    for ch, words in CLAIM_LEXICON.items():
        ids = _collect_token_ids(vocab, words)
        lexicon_stats[f"claim_ch{ch}"] = len(ids)
        for tid in ids:
            tok_clean = vocab[tid].lstrip("\u0120")
            word_half[tid, ch] = 0.5 if tok_clean in CLAIM_SHARED_LOW_WEIGHT else 1.5

    for ch, words in LEXICAL_FEATURES.items():
        ids = _collect_token_ids(vocab, words)
        lexicon_stats[f"lex_ch{ch}"] = len(ids)
        for tid in ids:
            word_half[tid, ch] = 1.5

    word_embeddings = np.concatenate([word_half, -word_half], axis=1).astype(np.float32)

    # 2. Position embeddings (F32): [CLS], claim zone, and constant-norm 2D sinusoidal circle!
    pos_half = np.zeros((cfg.max_pos, HALF_H), dtype=np.float32)
    base_pos = cfg.padding_idx + 1
    if base_pos < cfg.max_pos:
        pos_half[base_pos, CH_IS_CLS] = 2.0
    for t in range(CLAIM_ZONE_RANGE[0], CLAIM_ZONE_RANGE[1]):
        if base_pos + t < cfg.max_pos:
            pos_half[base_pos + t, CH_POS_CLAIM] = 2.0
    for t in range(CLAIM_ZONE_RANGE[1], cfg.max_seq_len):
        if base_pos + t < cfg.max_pos:
            angle = POS_OMEGA * float(t)
            pos_half[base_pos + t, CH_POS_COS] = POS_AMP * math.cos(angle)
            pos_half[base_pos + t, CH_POS_SIN] = POS_AMP * math.sin(angle)
    position_embeddings = np.concatenate([pos_half, -pos_half], axis=1).astype(np.float32)

    # 3. Token-type embedding: universal ANCHOR stabilizing LayerNorm std across all tokens.
    tt_half = np.zeros(HALF_H, dtype=np.float32)
    tt_half[CH_ANCHOR] = ANCHOR_VAL
    token_type_embeddings = _sym_vec(tt_half)

    # ANCHOR=6.0, pos^2=2.25, ~1-2 lexical flags -> std ~= 1.15 -> gamma = 1.15 keeps unit scale!
    emb_ln_w = np.full(HIDDEN, 1.15, dtype=np.float32)
    emb_ln_b = np.zeros(HIDDEN, dtype=np.float32)

    # 4. Layer 1: Claim gatherer + Focus-marker sinusoidal position broadcast + proximity FFN.
    l1 = _make_empty_layer()
    _make_claim_head(l1.wq, l1.wk, l1.wv, l1.wo, head_idx=0, out_gain=1.6)
    _make_focus_broadcast_head(l1.wq, l1.wk, l1.wv, l1.wo, head_idx=1, out_gain=1.0)
    l1.attn_ln_w.fill(1.15)
    _program_proximity_ffn(l1)
    l1.ff_ln_w.fill(1.18)

    # 5. Layer 2: Proximity-weighted guard detectors (NULL, bounded API, early exit, if/cmp).
    l2 = _make_empty_layer()
    _make_existence_head(
        l2.wq, l2.wk, l2.wv, l2.wo, head_idx=0,
        query_scale=6.0, key_channels={CH_G_NULL_SYM: 1.5},
        out_reg_ch=CH_REG_NULL_GUARD, out_gain=1.5, use_focus_proximity=True,
    )
    _make_existence_head(
        l2.wq, l2.wk, l2.wv, l2.wo, head_idx=1,
        query_scale=6.0, key_channels={CH_G_BOUNDED_API: 1.5},
        out_reg_ch=CH_REG_BOUNDED_API, out_gain=1.5, use_focus_proximity=True,
    )
    _make_existence_head(
        l2.wq, l2.wk, l2.wv, l2.wo, head_idx=2,
        query_scale=6.0, key_channels={CH_G_EARLY_EXIT: 1.5},
        out_reg_ch=CH_REG_EARLY_EXIT, out_gain=1.5, use_focus_proximity=True,
    )
    _make_existence_head(
        l2.wq, l2.wk, l2.wv, l2.wo, head_idx=3,
        query_scale=6.0, key_channels={CH_G_IF_CMP: 1.5},
        out_reg_ch=CH_REG_IF_CMP, out_gain=1.5, use_focus_proximity=True,
    )
    l2.attn_ln_w.fill(1.22)
    l2.ff_ln_w.fill(1.22)

    # 6. Layer 3: Sanitizer/lifecycle (prox), crit-sink (global + prox), other-sink (prox) + gates.
    l3 = _make_empty_layer()
    _make_existence_head(
        l3.wq, l3.wk, l3.wv, l3.wo, head_idx=0,
        query_scale=6.0, key_channels={CH_G_SANITIZE: 1.5, CH_G_LIFECYCLE: 1.5},
        out_reg_ch=CH_REG_CLEAN_LIFE, out_gain=1.6, use_focus_proximity=True,
    )
    _make_existence_head(
        l3.wq, l3.wk, l3.wv, l3.wo, head_idx=1,
        query_scale=6.0, key_channels={CH_S_UNBOUNDED_BUF: 1.5, CH_S_DANGEROUS_EXEC: 1.5},
        out_reg_ch=CH_REG_CRIT_SINK, out_gain=1.6, use_focus_proximity=False,
    )
    _make_existence_head(
        l3.wq, l3.wk, l3.wv, l3.wo, head_idx=2,
        query_scale=6.0,
        key_channels={CH_S_MEM_SCAN: 1.5, CH_S_ALLOC_CONV: 1.5, CH_S_WEAK_CRYPTO: 1.5},
        out_reg_ch=CH_REG_OTHER_SINK, out_gain=1.6, use_focus_proximity=True,
    )
    _make_existence_head(
        l3.wq, l3.wk, l3.wv, l3.wo, head_idx=3,
        query_scale=6.0, key_channels={CH_S_UNBOUNDED_BUF: 1.5, CH_S_DANGEROUS_EXEC: 1.5},
        out_reg_ch=CH_REG_CRIT_SINK_NEAR, out_gain=1.6, use_focus_proximity=True,
    )
    l3.attn_ln_w.fill(1.25)

    # Layer 3 FFN: compile saturated conjunction gates into paired GELU neurons.
    gate_meta = []
    neuron = 0
    for name, terms, threshold, scale, out_slot, vuln_delta in CONJUNCTION_GATES:
        spec = {ch: scale * w for ch, w in terms}
        step = 0.70
        amp = 1.0 / (scale * step)
        l3.ff1_w[neuron] = _sym_row(spec)
        l3.ff1_b[neuron] = -scale * threshold
        l3.ff2_w[out_slot, neuron] = 1.2 * amp
        l3.ff2_w[out_slot + HALF_H, neuron] = -1.2 * amp
        on_idx = neuron
        neuron += 1
        l3.ff1_w[neuron] = _sym_row(spec)
        l3.ff1_b[neuron] = -scale * (threshold + step)
        l3.ff2_w[out_slot, neuron] = -1.2 * amp
        l3.ff2_w[out_slot + HALF_H, neuron] = 1.2 * amp
        cap_idx = neuron
        neuron += 1
        gate_meta.append(
            {
                "name": name,
                "on_neuron": on_idx,
                "cap_neuron": cap_idx,
                "amp": amp,
                "out_slot": out_slot,
                "vuln_delta": vuln_delta,
            }
        )
    assert neuron <= INTERMEDIATE
    l3.ff_ln_w.fill(1.00)

    # 7. Classification head: cls_dense passes gate channels straight through tanh.
    cls_dense_w = np.zeros((HIDDEN, HIDDEN), dtype=np.float32)
    cls_dense_b = np.zeros(HIDDEN, dtype=np.float32)
    cls_out_w = np.zeros((NUM_LABELS, HIDDEN), dtype=np.float32)
    cls_out_b = np.array(
        [-0.5 * BASELINE_TP_LOGIT_DELTA, 0.5 * BASELINE_TP_LOGIT_DELTA], dtype=np.float32
    )
    for g in gate_meta:
        slot = g["out_slot"]
        cls_dense_w[slot] = _sym_row({slot: 2.0})
        cls_dense_w[slot + HALF_H] = _sym_row({slot: -2.0})
        cls_out_w[1, slot] = 0.5 * g["vuln_delta"]
        cls_out_w[0, slot] = -0.5 * g["vuln_delta"]

    model = MapleNnModel(
        magic=MAGIC_V2,
        version=FORMAT_VERSION_V2,
        quant_type=QUANT_Q4_0_F32,
        config=cfg,
        vocab=vocab,
        merges=merges,
        raw_tokenizer_blob=tok_blob,
        word_embeddings=word_embeddings,
        position_embeddings=position_embeddings,
        token_type_embeddings=token_type_embeddings,
        emb_ln_w=emb_ln_w,
        emb_ln_b=emb_ln_b,
        layers_f32=[l1, l2, l3],
        cls_dense_w=cls_dense_w,
        cls_dense_b=cls_dense_b,
        cls_out_w=cls_out_w,
        cls_out_b=cls_out_b,
    )
    meta = {
        "version": "wsp-v2-focus-proximity",
        "lexicon_stats": lexicon_stats,
        "gates": gate_meta,
    }
    return model, meta


def run_unit_probes(model: MapleNnModel, meta: dict) -> List[dict]:
    """Runs purely synthetic textbook C probes (incl. focus-proximity & CWE-252/253 tests)."""
    tok = BpeTokenizer(model.vocab, model.merges, model.config)
    pad_lines = "".join(f"  int filler_v{i} = {i} + 1;\n" for i in range(12))
    probes = [
        # 1. CWE-253 wrong-return-check adjacent guard -> safe
        (
            "safe_wrong_return_checked",
            "c", "maple/wrong-return-check",
            "int f() {\n  int x = 0;\n>>>  if (scanf(\"%d\", &x) != 1) { return -1; }\n  return x;\n}",
            "safe",
        ),
        # 2. CWE-252 unchecked-return adjacent guard (if + return) -> safe
        (
            "safe_unchecked_ret_guarded",
            "c", "maple/unchecked-return",
            "int f() {\n  int x = 0;\n>>>  if (scanf(\"%d\", &x) != 1) { return -1; }\n  return x;\n}",
            "safe",
        ),
        # 3. CWE-252 unchecked-return adjacent NULL check -> safe
        (
            "safe_unchecked_ret_fgets_null",
            "c", "maple/unchecked-return",
            "int f(char *b) {\n>>>  if (fgets(b, 64, stdin) == NULL) { return -1; }\n  return 0;\n}",
            "safe",
        ),
        # 4. CWE-252 unchecked-return unguarded focus -> vuln
        (
            "vuln_unchecked_ret_discarded",
            "c", "maple/unchecked-return",
            "int f() {\n  int x = 0;\n>>>  scanf(\"%d\", &x);\n  return x;\n}",
            "vuln",
        ),
        # 5. FOCUS-PROXIMITY TEST: CWE-252 distant guard 12 lines away must NOT suppress >>> scanf!
        (
            "vuln_unchecked_ret_distant_guard",
            "c", "maple/unchecked-return",
            "int f(int ok) {\n  if (ok == 0) { return -1; }\n" + pad_lines + "  int x = 0;\n>>>  scanf(\"%d\", &x);\n  return x;\n}",
            "vuln",
        ),
        # 6. Buffer overflow unbounded strcpy -> vuln
        (
            "vuln_buffer_strcpy",
            "c", "maple/buffer-overflow",
            "void f(char *s) {\n  char buf[32];\n>>>  strcpy(buf, s);\n}",
            "vuln",
        ),
        # 7. Buffer overflow bounded snprintf/sizeof adjacent -> safe
        (
            "safe_buffer_snprintf_sizeof",
            "c", "maple/buffer-overflow",
            "void f(const char *s) {\n  char buf[32];\n>>>  snprintf(buf, sizeof(buf), \"%s\", s);\n}",
            "safe",
        ),
        # 8. Null-deref adjacent NULL guard -> safe
        (
            "safe_null_deref_guarded",
            "c", "maple/null-deref",
            "void f(int *p) {\n>>>  if (p == NULL) { return; }\n  *p = 42;\n}",
            "safe",
        ),
        # 9. Null-deref unguarded malloc deref -> vuln
        (
            "vuln_null_deref_unchecked",
            "c", "maple/null-deref",
            "void f(int n) {\n  int *p = malloc(n);\n>>>  *p = 42;\n}",
            "vuln",
        ),
        # 10. FOCUS-PROXIMITY TEST: NULL guard 12 lines above must NOT suppress >>> *p = 42!
        (
            "vuln_null_deref_distant_guard",
            "c", "maple/null-deref",
            "void f(int *q, int *p) {\n  if (q == NULL) { return; }\n" + pad_lines + ">>>  *p = 42;\n}",
            "vuln",
        ),
        # 11. OOB-read bounded adjacent -> safe
        (
            "safe_oob_read_bounded",
            "c", "maple/oob-read",
            "int f(const char *s) {\n  char b[32];\n>>>  strncpy(b, s, sizeof(b));\n  return b[0];\n}",
            "safe",
        ),
        # 12. Use-after-free guarded cleanup adjacent -> safe
        (
            "safe_lifecycle_guarded_cleanup",
            "c", "maple/use-after-free",
            "void f(char *p) {\n  if (p == NULL) return;\n>>>  free(p);\n  p = NULL;\n}",
            "safe",
        ),
        # 13. CMDi system() -> vuln
        (
            "vuln_cmdi_system",
            "c", "maple/cmdi",
            "void f(const char *cmd) {\n>>>  system(cmd);\n}",
            "vuln",
        ),
        # 14. Int-overflow malloc(atoi(s)) -> vuln
        (
            "vuln_int_overflow_malloc_atoi",
            "c", "maple/int-overflow",
            "void f(const char *s) {\n  int n = atoi(s);\n>>>  char *p = malloc(n);\n}",
            "vuln",
        ),
        # 15. Uncontrolled allocation / resource exhaustion bounded if -> safe
        (
            "safe_resource_bounded_if",
            "c", "maple/uncontrolled-allocation",
            "void f(size_t n) {\n>>>  if (n > 0 && n <= MAX_SIZE) { char *p = calloc(n, sizeof(char)); }\n}",
            "safe",
        ),
        # 16. Resource exhaustion bounded limit -> safe
        (
            "safe_resource_exhaustion_limit",
            "c", "maple/resource-exhaustion",
            "void f(size_t n) {\n>>>  if (n <= MAX_SIZE) { char *p = calloc(n, sizeof(char)); }\n}",
            "safe",
        ),
    ]
    results = []
    for name, lang, rule, code, expect in probes:
        prompt = format_ast_sast_input(lang, rule, code)
        ids = tok.encode(prompt, max_seq_len=256)
        logits, probs, trace = forward_tokens(model, ids, quantize_activations=True, return_trace=True)
        assert trace is not None
        ffn_act = trace["layers"][2]["ffn_act_cls"]
        active_gates = []
        for g in meta["gates"]:
            val = float(ffn_act[g["on_neuron"]] - ffn_act[g["cap_neuron"]]) * g["amp"]
            if val > 0.15:
                active_gates.append(f"{g['name']}={val:.2f}")
        clm_regs = trace["layers"][0]["x_out_cls"][CH_CLM_NUMERIC : CH_CLM_UNCHECKED + 1]
        l2_regs = trace["layers"][1]["x_after_attn_cls"][[CH_REG_NULL_GUARD, CH_REG_BOUNDED_API, CH_REG_EARLY_EXIT, CH_REG_IF_CMP]]
        l3_regs = trace["layers"][2]["x_after_attn_cls"][[CH_REG_CLEAN_LIFE, CH_REG_CRIT_SINK, CH_REG_OTHER_SINK, CH_REG_CRIT_SINK_NEAR]]
        results.append(
            {
                "name": name,
                "expect": expect,
                "prob_vuln": float(probs[1]),
                "logits": [float(logits[0]), float(logits[1])],
                "clm_regs": [float(v) for v in clm_regs],
                "l2_regs": [float(v) for v in l2_regs],
                "l3_regs": [float(v) for v in l3_regs],
                "active_gates": active_gates,
            }
        )
    return results


def main() -> None:
    default_dir = Path.home() / "Downloads"
    parser = argparse.ArgumentParser(description="Compile WSP v2 Focus-Proximity zero-gradient SAST MAPLENN2 Transformer.")
    parser.add_argument(
        "--vocab-from",
        default=str(default_dir / "sast-4l-qwen7b-clean-q4.maplenn"),
        help="Source MAPLENN file to extract BPE vocabulary and merges from (weights are NOT used!).",
    )
    parser.add_argument(
        "--output",
        default=str(default_dir / "sast-wsp-analytic-v2.maplenn"),
        help="Output MAPLENN2 Q4_0 file path.",
    )
    args = parser.parse_args()

    model, meta = build_analytic_sast_model(args.vocab_from)
    n_bytes = write_maplenn(args.output, model, quant_type=QUANT_Q4_0_F32)
    print(f"Wrote {args.output}: {n_bytes:,} bytes ({n_bytes / 1e6:.3f} MB)")
    print("Lexicon token counts:", meta["lexicon_stats"])
    print("\n--- WSP v2 Analytic Circuit Unit Probes (Zero Training / Zero Benchmark Data) ---")
    ok = 0
    t0 = time.perf_counter()
    probes = run_unit_probes(model, meta)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    for r in probes:
        pred = "vuln" if r["prob_vuln"] >= 0.5 else "safe"
        hit = pred == r["expect"]
        ok += int(hit)
        print(
            f"  [{'OK' if hit else 'MISS'}] {r['name']:34s} p_vuln={r['prob_vuln']:.3f} "
            f"expect={r['expect']:4s} gates={r['active_gates']}"
        )
        print(
            f"         clm={[round(x,2) for x in r['clm_regs']]} "
            f"l2={[round(x,2) for x in r['l2_regs']]} l3={[round(x,2) for x in r['l3_regs']]}"
        )
    print(f"Unit probes passed: {ok}/{len(probes)} (Python forward: {dt_ms / len(probes):.2f} ms/slice)")


if __name__ == "__main__":
    main()
