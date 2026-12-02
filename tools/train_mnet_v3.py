#!/usr/bin/env python3
"""
Maple MNET0003 Dual INT8 Micro-Classifier Trainer.

Trains and exports two quantized INT8 sparse-feature 2-layer MLPs in exact
`MNET0003` binary format (bit-exact with `maple_infer_int8` AArch64 NEON /
x86_64 SSE2 assembly kernel and `crates/maple-lower/src/mnet.rs`):

  1. `api_role_v3.mnet`      (`768 -> 32 ReLU -> 28`, 25,736 bytes)
     - Buckets `0..512`:  Exact lexical/callsite FNV-1a features from `train_mnet.py`
     - Buckets `512..592`: Zero-collision repo call-graph, CFG body, return-contract,
                          charset-lattice, and pairwise interaction features
     - Classes `0..24`:   Exact 24 API security roles from `train_mnet.py`
     - Classes `24..28`:  `ASSERTION_GUARD`, `FRAMEWORK_SINK_WRAPPER`,
                          `NULLABLE_CONTRACT`, `NONNULL_CONTRACT`

  2. `config_secret_v3.mnet` (`256 -> 32 ReLU -> 3`, 8,452 bytes)
     - Buckets `0..128`:  Hashed key (`kt:`) and section (`ks:`) tokens
     - Buckets `128..184`: Shannon entropy, repo-wide key frequency/ALL_UPPER/z-score
                          distributional stats, charset/token shape, length, and
                          pairwise interaction features
     - Classes `0..3`:    `BENIGN_SCHEMA`, `HARDCODED_SECRET`, `PLACEHOLDER_REF`

Combines real-framework features mined by `tools/mine_framework_graph.py` with
Maple's existing 24-class API lexical corpus (`tools/train_mnet.py`) and rich
name-ablated / obfuscated-identifier structural corpora so both models generalize
from pure structural, graph, CFG, charset, and distributional entropy invariants.
"""

from __future__ import annotations

import argparse
import json
import math
import random
import string
import struct
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

# Import Maple's existing 24-class lexical dataset & bit-exact hashing
TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import mine_framework_graph as mfg  # noqa: E402
import train_mnet as mnet2  # noqa: E402


# =============================================================================
# Exact MNET0003 Binary ABI Constants
# =============================================================================

MNET3_MAGIC = b"MNET0003"
HIDDEN_DIM = 32

API_INPUT_DIM = 768
API_LEX_DIM = 512
API_NUM_CLASSES = 28
API_EXPECTED_SIZE = (
    24
    + (API_INPUT_DIM * HIDDEN_DIM)
    + (HIDDEN_DIM * 4)
    + (API_NUM_CLASSES * HIDDEN_DIM)
    + (API_NUM_CLASSES * 4)
)
assert API_EXPECTED_SIZE == 25_736

CFG_INPUT_DIM = 256
CFG_LEX_DIM = 128
CFG_NUM_CLASSES = 3
CFG_EXPECTED_SIZE = (
    24
    + (CFG_INPUT_DIM * HIDDEN_DIM)
    + (HIDDEN_DIM * 4)
    + (CFG_NUM_CLASSES * HIDDEN_DIM)
    + (CFG_NUM_CLASSES * 4)
)
assert CFG_EXPECTED_SIZE == 8_452

API_CLASS_NAMES = list(mnet2.CLASS_NAMES) + [
    "ASSERTION_GUARD",         # 24
    "FRAMEWORK_SINK_WRAPPER",  # 25
    "NULLABLE_CONTRACT",       # 26
    "NONNULL_CONTRACT",        # 27
]
assert len(API_CLASS_NAMES) == API_NUM_CLASSES
API_NAME_TO_CLS = {name: i for i, name in enumerate(API_CLASS_NAMES)}

CLS_ASSERTION_GUARD = 24
CLS_FRAMEWORK_SINK_WRAPPER = 25
CLS_NULLABLE_CONTRACT = 26
CLS_NONNULL_CONTRACT = 27

CFG_CLASS_NAMES = [
    "BENIGN_SCHEMA",     # 0
    "HARDCODED_SECRET",  # 1
    "PLACEHOLDER_REF",   # 2
]
CFG_NAME_TO_CLS = {name: i for i, name in enumerate(CFG_CLASS_NAMES)}
CFG_BENIGN = 0
CFG_SECRET = 1
CFG_PLACEHOLDER = 2


# =============================================================================
# Bit-Exact Integer Inference & MNET0003 Serialization
# =============================================================================


def infer_int8_scalar(
    w1: Sequence[int],
    b1: Sequence[int],
    w2: Sequence[int],
    b2: Sequence[int],
    shift1: int,
    num_classes: int,
    features: Sequence[int],
) -> Tuple[List[int], int]:
    """Bit-exact mirror of `maple_infer_int8` assembly kernel."""
    h = list(b1)
    for f in features:
        base = f * HIDDEN_DIM
        for j in range(HIDDEN_DIM):
            h[j] += w1[base + j]

    h_q = [0] * HIDDEN_DIM
    max_hq = 0
    for j in range(HIDDEN_DIM):
        v = h[j]
        if v <= 0:
            q = 0
        else:
            q = v >> shift1
            if q > 127:
                q = 127
        h_q[j] = q
        if q > max_hq:
            max_hq = q

    logits = [0] * num_classes
    for c in range(num_classes):
        acc = b2[c]
        base = c * HIDDEN_DIM
        for j in range(HIDDEN_DIM):
            acc += h_q[j] * w2[base + j]
        logits[c] = acc
    return logits, max_hq


def infer_int8_batch_numpy(
    w1_mat: np.ndarray,  # (input_dim, 32) int32
    b1_vec: np.ndarray,  # (32,) int32
    w2_mat: np.ndarray,  # (num_classes, 32) int32
    b2_vec: np.ndarray,  # (num_classes,) int32
    shift1: int,
    feats_list: Sequence[Sequence[int]],
) -> Tuple[np.ndarray, int]:
    """Vectorized exact-integer mirror of `maple_infer_int8` (verified bit-exact)."""
    n = len(feats_list)
    h = np.broadcast_to(b1_vec.astype(np.int64), (n, HIDDEN_DIM)).copy()
    w1_i64 = w1_mat.astype(np.int64)
    for i, fl in enumerate(feats_list):
        if fl:
            h[i] += np.sum(w1_i64[fl], axis=0)
    h_pos = np.maximum(h, 0)
    h_q = np.minimum(h_pos >> shift1, 127)
    max_hq = int(np.max(h_q)) if n > 0 else 0
    logits = h_q @ w2_mat.astype(np.int64).T + b2_vec.astype(np.int64)
    return logits.astype(np.int32), max_hq


def serialize_mnet3(
    w1: Sequence[int],
    b1: Sequence[int],
    w2: Sequence[int],
    b2: Sequence[int],
    input_dim: int,
    num_classes: int,
    shift1: int,
) -> bytes:
    assert len(w1) == input_dim * HIDDEN_DIM
    assert len(b1) == HIDDEN_DIM
    assert len(w2) == num_classes * HIDDEN_DIM
    assert len(b2) == num_classes
    assert 0 <= shift1 <= 31

    header = MNET3_MAGIC + struct.pack("<4I", input_dim, HIDDEN_DIM, num_classes, shift1)
    blob = (
        header
        + struct.pack(f"<{len(w1)}b", *w1)
        + struct.pack(f"<{len(b1)}i", *b1)
        + struct.pack(f"<{len(w2)}b", *w2)
        + struct.pack(f"<{len(b2)}i", *b2)
    )
    expected = 24 + input_dim * HIDDEN_DIM + HIDDEN_DIM * 4 + num_classes * HIDDEN_DIM + num_classes * 4
    assert len(blob) == expected, f"Expected {expected}, got {len(blob)}"
    return blob


def deserialize_mnet3(
    blob: bytes, expected_input_dim: int, expected_num_classes: int
) -> Tuple[List[int], List[int], List[int], List[int], int]:
    assert blob[:8] == MNET3_MAGIC, f"Bad magic: {blob[:8]!r}"
    in_dim, hid_dim, n_cls, shift1 = struct.unpack_from("<4I", blob, 8)
    assert (in_dim, hid_dim, n_cls) == (expected_input_dim, HIDDEN_DIM, expected_num_classes)
    assert 0 <= shift1 <= 31

    w1_off = 24
    b1_off = w1_off + in_dim * HIDDEN_DIM
    w2_off = b1_off + HIDDEN_DIM * 4
    b2_off = w2_off + n_cls * HIDDEN_DIM
    assert b2_off + n_cls * 4 == len(blob)

    w1 = list(struct.unpack_from(f"<{in_dim * HIDDEN_DIM}b", blob, w1_off))
    b1 = list(struct.unpack_from(f"<{HIDDEN_DIM}i", blob, b1_off))
    w2 = list(struct.unpack_from(f"<{n_cls * HIDDEN_DIM}b", blob, w2_off))
    b2 = list(struct.unpack_from(f"<{n_cls}i", blob, b2_off))
    return w1, b1, w2, b2, shift1


def verify_bit_exact(
    w1: Sequence[int],
    b1: Sequence[int],
    w2: Sequence[int],
    b2: Sequence[int],
    input_dim: int,
    num_classes: int,
    shift1: int,
    feats_sample: Sequence[Sequence[int]],
) -> None:
    w1_m = np.array(w1, dtype=np.int32).reshape(input_dim, HIDDEN_DIM)
    b1_v = np.array(b1, dtype=np.int32)
    w2_m = np.array(w2, dtype=np.int32).reshape(num_classes, HIDDEN_DIM)
    b2_v = np.array(b2, dtype=np.int32)
    batch_logits, _ = infer_int8_batch_numpy(w1_m, b1_v, w2_m, b2_v, shift1, feats_sample)
    for i, fl in enumerate(feats_sample):
        sc_logits, _ = infer_int8_scalar(w1, b1, w2, b2, shift1, num_classes, fl)
        assert sc_logits == batch_logits[i].tolist(), f"Mismatch at {i}: {sc_logits} vs {batch_logits[i]}"


# =============================================================================
# MODEL 1: `api_role_v3.mnet` (768 -> 32 ReLU -> 28)
# =============================================================================


@dataclass(frozen=True)
class ApiV3Example:
    callsite: mnet2.CallsiteExample
    # Repo graph / structural / lattice context (buckets 512..591)
    has_repo_graph_context: bool = False
    in_degree: int = 0
    out_degree: int = 0
    ret_used_sites: int = 0
    null_check_ratio: float = 0.0
    in_condition_ratio: float = 0.0
    const_arg_ratio: float = 0.0
    tainted_arg_ratio: float = 0.0
    has_body: bool = False
    is_macro_def: bool = False
    body_has_noreturn_on_param_guard: bool = False
    body_has_direct_sink: bool = False
    body_has_external_source: bool = False
    body_has_loop: bool = False
    body_has_branch: bool = False
    body_lines: int = 0
    is_recursive: bool = False
    has_http_caller: bool = False
    has_internal_caller: bool = False
    is_method_on_class: bool = False
    returns_bool_or_void: bool = False
    call_has_null_cmp_arg: bool = False
    clears_single_quote: bool = False
    clears_double_quote: bool = False
    clears_angle_brackets: bool = False
    clears_shell_meta: bool = False
    clears_path_sep: bool = False
    clears_crlf: bool = False
    clears_non_alnum: bool = False
    param_to_ret_taint_preserved: bool = False
    param_to_ret_sanitized: bool = False
    param_typestate_out_set: bool = False
    body_has_regex_or_replace: bool = False
    body_has_alloc_ret: bool = False
    label: int = mnet2.CLS_NONE
    is_hard_negative: bool = False
    is_obfuscated: bool = False
    sample_weight: float = 1.0


def extract_api_v3_features(ex: ApiV3Example) -> List[int]:
    """
    Bit-exact `MNET0003` API feature extractor:
      - Buckets 0..512:  Exact `train_mnet.extract_features(ex.callsite)`
      - Buckets 512..592: Zero-collision Graph + Structural + Lattice + Pairwise buckets
    """
    buckets = set(mnet2.extract_features(ex.callsite))

    if not ex.has_repo_graph_context:
        return sorted(buckets)

    buckets.add(512)

    # 513..519: in_degree
    if ex.in_degree == 0:
        buckets.add(513)
    if ex.in_degree >= 1:
        buckets.add(514)
    if ex.in_degree >= 2:
        buckets.add(515)
    if ex.in_degree >= 4:
        buckets.add(516)
    if ex.in_degree >= 8:
        buckets.add(517)
    if ex.in_degree >= 16:
        buckets.add(518)
    if ex.in_degree >= 32:
        buckets.add(519)

    # 520..523: out_degree
    if ex.out_degree == 0:
        buckets.add(520)
    if ex.out_degree >= 1:
        buckets.add(521)
    if ex.out_degree >= 3:
        buckets.add(522)
    if ex.out_degree >= 8:
        buckets.add(523)

    # 524..532: return-value usage & Engler null-check contract ratios
    if ex.ret_used_sites >= 3:
        buckets.add(524)
    if ex.ret_used_sites >= 6:
        buckets.add(525)
    if ex.ret_used_sites >= 12:
        buckets.add(526)
    if ex.ret_used_sites >= 3:
        if ex.null_check_ratio == 0.0:
            buckets.add(527)
        if ex.null_check_ratio < 0.15:
            buckets.add(528)
        if ex.null_check_ratio >= 0.25:
            buckets.add(529)
        if ex.null_check_ratio >= 0.50:
            buckets.add(530)
        if ex.null_check_ratio >= 0.70:
            buckets.add(531)
        if ex.null_check_ratio >= 0.85:
            buckets.add(532)

    # 533..543: condition, const-arg, and tainted-arg ratios
    if ex.in_condition_ratio >= 0.25:
        buckets.add(533)
    if ex.in_condition_ratio >= 0.50:
        buckets.add(534)
    if ex.in_condition_ratio >= 0.75:
        buckets.add(535)
    if ex.const_arg_ratio >= 0.25:
        buckets.add(536)
    if ex.const_arg_ratio >= 0.50:
        buckets.add(537)
    if ex.const_arg_ratio >= 0.75:
        buckets.add(538)
    if ex.const_arg_ratio >= 0.90:
        buckets.add(539)
    if ex.in_degree >= 2 and ex.tainted_arg_ratio == 0.0:
        buckets.add(540)
    if ex.tainted_arg_ratio >= 0.25:
        buckets.add(541)
    if ex.tainted_arg_ratio >= 0.50:
        buckets.add(542)
    if ex.tainted_arg_ratio >= 0.75:
        buckets.add(543)

    # 544..559: body & caller structure
    if ex.has_body:
        buckets.add(544)
    if ex.is_macro_def:
        buckets.add(545)
    if ex.body_has_noreturn_on_param_guard:
        buckets.add(546)
    if ex.body_has_direct_sink:
        buckets.add(547)
    if ex.body_has_external_source:
        buckets.add(548)
    if ex.body_has_loop:
        buckets.add(549)
    if ex.body_has_branch:
        buckets.add(550)
    if ex.has_body and ex.body_lines <= 8:
        buckets.add(551)
    if ex.has_body and 9 <= ex.body_lines <= 40:
        buckets.add(552)
    if ex.has_body and ex.body_lines > 40:
        buckets.add(553)
    if ex.is_recursive:
        buckets.add(554)
    if ex.has_http_caller:
        buckets.add(555)
    if ex.has_internal_caller:
        buckets.add(556)
    if ex.is_method_on_class:
        buckets.add(557)
    if ex.returns_bool_or_void:
        buckets.add(558)
    if ex.call_has_null_cmp_arg:
        buckets.add(559)

    # 560..571: charset reduction & dataflow lattice summaries
    if ex.clears_single_quote:
        buckets.add(560)
    if ex.clears_double_quote:
        buckets.add(561)
    if ex.clears_angle_brackets:
        buckets.add(562)
    if ex.clears_shell_meta:
        buckets.add(563)
    if ex.clears_path_sep:
        buckets.add(564)
    if ex.clears_crlf:
        buckets.add(565)
    if ex.clears_non_alnum:
        buckets.add(566)
    if ex.param_to_ret_taint_preserved:
        buckets.add(567)
    if ex.param_to_ret_sanitized:
        buckets.add(568)
    if ex.param_typestate_out_set:
        buckets.add(569)
    if ex.body_has_regex_or_replace:
        buckets.add(570)
    if ex.body_has_alloc_ret:
        buckets.add(571)

    # 572..591: exact pairwise interactions
    if ex.body_has_noreturn_on_param_guard and (ex.in_degree >= 1 or ex.is_macro_def):
        buckets.add(572)
    if ex.body_has_noreturn_on_param_guard and ex.call_has_null_cmp_arg:
        buckets.add(573)
    if (
        ex.body_has_direct_sink
        and ex.has_internal_caller
        and (not ex.has_http_caller)
        and (not ex.body_has_external_source)
    ):
        buckets.add(574)
    if (
        ex.body_has_direct_sink
        and ex.in_degree >= 2
        and (not ex.has_http_caller)
        and (not ex.body_has_external_source)
    ):
        buckets.add(575)
    if (
        ex.body_has_direct_sink
        and ex.is_method_on_class
        and (not ex.body_has_external_source)
        and ex.tainted_arg_ratio == 0.0
    ):
        buckets.add(576)
    if ex.ret_used_sites >= 4 and ex.null_check_ratio >= 0.70:
        buckets.add(577)
    if ex.ret_used_sites >= 4 and ex.null_check_ratio < 0.15:
        buckets.add(578)
    if ex.ret_used_sites >= 8 and ex.null_check_ratio == 0.0:
        buckets.add(579)
    if ex.clears_angle_brackets and (not ex.body_has_direct_sink) and ex.param_to_ret_sanitized:
        buckets.add(580)
    if ex.clears_single_quote and (not ex.body_has_direct_sink) and ex.param_to_ret_sanitized:
        buckets.add(581)
    if ex.clears_shell_meta and (not ex.body_has_direct_sink) and ex.param_to_ret_sanitized:
        buckets.add(582)
    if ex.clears_path_sep and (not ex.body_has_direct_sink) and ex.param_to_ret_sanitized:
        buckets.add(583)
    if ex.clears_non_alnum and (not ex.body_has_direct_sink):
        buckets.add(584)
    if ex.in_condition_ratio >= 0.50 and ex.returns_bool_or_void and (not ex.body_has_direct_sink):
        buckets.add(585)
    if ex.is_macro_def and ex.call_has_null_cmp_arg and ex.in_degree >= 2:
        buckets.add(586)
    if ex.body_has_external_source and (not ex.has_internal_caller):
        buckets.add(587)
    if ex.body_has_direct_sink and ex.body_has_external_source:
        buckets.add(588)
    if ex.body_has_direct_sink and ex.has_http_caller:
        buckets.add(589)
    if (
        ex.in_degree == 0
        and ex.body_has_direct_sink
        and (not ex.body_has_external_source)
        and ex.is_method_on_class
    ):
        buckets.add(590)
    if ex.const_arg_ratio >= 0.75 and ex.body_has_direct_sink and (not ex.body_has_external_source):
        buckets.add(591)

    return sorted(buckets)


def _rand_obf_ident(rng: random.Random, split: str) -> str:
    """Generates completely obfuscated identifiers using disjoint train/val pools."""
    if split == "train":
        prefixes = ["fn", "op", "p", "q", "v", "w", "m", "k", "r", "t", "u", "n", "a", "b", "c", "d"]
        suffixes = ["0", "1", "2", "3", "4", "7", "9", "x", "y", "a1", "b2", "c3", "m0", "k7", "v4", "p8"]
    else:
        prefixes = ["zz", "qx", "yx", "jv", "hx", "wk", "nx", "dx", "fx", "gx", "lx", "zx"]
        suffixes = ["88", "91", "95", "99", "q1", "z9", "x7", "k5", "v8", "m9", "p3", "r6"]
    style = rng.randint(0, 3)
    p = rng.choice(prefixes)
    s = rng.choice(suffixes)
    if style == 0:
        return f"{p}_{s}"
    if style == 1:
        return f"{p}{s}"
    if style == 2:
        return f"{p}_{rng.choice(prefixes)}{s}"
    return f"{p.upper()}_{s.upper()}"


def _rand_obf_recv(rng: random.Random, split: str, is_method: bool) -> Tuple[str, str]:
    if not is_method and rng.random() < 0.75:
        return "", ""
    base = _rand_obf_ident(rng, split).lower()
    rtype = f"T{base.replace('_', '').capitalize()}" if rng.random() < 0.5 else ""
    return base, rtype


def _obfuscate_api_example(ex: ApiV3Example, rng: random.Random, split: str) -> ApiV3Example:
    """Creates a name-ablated copy keeping 100% of structural/graph features intact."""
    rraw, rtype = _rand_obf_recv(rng, split, ex.is_method_on_class)
    cs = mnet2.CallsiteExample(
        callee_name=_rand_obf_ident(rng, split),
        receiver_raw=rraw,
        receiver_type=rtype,
        arg_count=ex.callsite.arg_count,
        lang=ex.callsite.lang,
        has_sql_tpl=ex.callsite.has_sql_tpl,
        has_html_tpl=ex.callsite.has_html_tpl,
        has_bash_tpl=ex.callsite.has_bash_tpl,
        has_url_arg=ex.callsite.has_url_arg,
        is_in_condition=ex.callsite.is_in_condition,
        has_out_ref=ex.callsite.has_out_ref,
        label=ex.label if ex.label < mnet2.NUM_CLASSES else mnet2.CLS_NONE,
    )
    return ApiV3Example(
        callsite=cs,
        has_repo_graph_context=ex.has_repo_graph_context,
        in_degree=ex.in_degree,
        out_degree=ex.out_degree,
        ret_used_sites=ex.ret_used_sites,
        null_check_ratio=ex.null_check_ratio,
        in_condition_ratio=ex.in_condition_ratio,
        const_arg_ratio=ex.const_arg_ratio,
        tainted_arg_ratio=ex.tainted_arg_ratio,
        has_body=ex.has_body,
        is_macro_def=ex.is_macro_def,
        body_has_noreturn_on_param_guard=ex.body_has_noreturn_on_param_guard,
        body_has_direct_sink=ex.body_has_direct_sink,
        body_has_external_source=ex.body_has_external_source,
        body_has_loop=ex.body_has_loop,
        body_has_branch=ex.body_has_branch,
        body_lines=ex.body_lines,
        is_recursive=ex.is_recursive,
        has_http_caller=ex.has_http_caller,
        has_internal_caller=ex.has_internal_caller,
        is_method_on_class=ex.is_method_on_class,
        returns_bool_or_void=ex.returns_bool_or_void,
        call_has_null_cmp_arg=ex.call_has_null_cmp_arg,
        clears_single_quote=ex.clears_single_quote,
        clears_double_quote=ex.clears_double_quote,
        clears_angle_brackets=ex.clears_angle_brackets,
        clears_shell_meta=ex.clears_shell_meta,
        clears_path_sep=ex.clears_path_sep,
        clears_crlf=ex.clears_crlf,
        clears_non_alnum=ex.clears_non_alnum,
        param_to_ret_taint_preserved=ex.param_to_ret_taint_preserved,
        param_to_ret_sanitized=ex.param_to_ret_sanitized,
        param_typestate_out_set=ex.param_typestate_out_set,
        body_has_regex_or_replace=ex.body_has_regex_or_replace,
        body_has_alloc_ret=ex.body_has_alloc_ret,
        label=ex.label,
        is_hard_negative=ex.is_hard_negative,
        is_obfuscated=True,
        sample_weight=ex.sample_weight,
    )


def _mined_func_to_api_example(row: Dict[str, object]) -> Optional[ApiV3Example]:
    lbl_name = str(row.get("label", ""))
    if lbl_name not in API_NAME_TO_CLS:
        return None
    lbl = API_NAME_TO_CLS[lbl_name]
    cs = mnet2.CallsiteExample(
        callee_name=str(row.get("callee_name", "")),
        receiver_raw=str(row.get("receiver_raw", "")),
        receiver_type=str(row.get("receiver_type", "")),
        arg_count=int(row.get("arg_count", 1)),
        lang=str(row.get("lang", "")),
        has_sql_tpl=bool(row.get("has_sql_tpl", False)),
        has_html_tpl=bool(row.get("has_html_tpl", False)),
        has_bash_tpl=bool(row.get("has_bash_tpl", False)),
        has_url_arg=bool(row.get("has_url_arg", False)),
        is_in_condition=bool(row.get("is_in_condition", False)),
        has_out_ref=bool(row.get("has_out_ref", False)),
        label=lbl if lbl < mnet2.NUM_CLASSES else mnet2.CLS_NONE,
    )
    return ApiV3Example(
        callsite=cs,
        has_repo_graph_context=True,
        in_degree=int(row.get("in_degree", 0)),
        out_degree=int(row.get("out_degree", 0)),
        ret_used_sites=int(row.get("ret_used_sites", 0)),
        null_check_ratio=float(row.get("null_check_ratio", 0.0)),
        in_condition_ratio=float(row.get("in_condition_ratio", 0.0)),
        const_arg_ratio=float(row.get("const_arg_ratio", 0.0)),
        tainted_arg_ratio=float(row.get("tainted_arg_ratio", 0.0)),
        has_body=bool(row.get("has_body", True)),
        is_macro_def=bool(row.get("is_macro_def", False)),
        body_has_noreturn_on_param_guard=bool(row.get("body_has_noreturn_on_param_guard", False)),
        body_has_direct_sink=bool(row.get("body_has_direct_sink", False)),
        body_has_external_source=bool(row.get("body_has_external_source", False)),
        body_has_loop=bool(row.get("body_has_loop", False)),
        body_has_branch=bool(row.get("body_has_branch", False)),
        body_lines=int(row.get("body_lines", 10)),
        is_recursive=bool(row.get("is_recursive", False)),
        has_http_caller=bool(row.get("has_http_caller", False)),
        has_internal_caller=bool(row.get("has_internal_caller", False)),
        is_method_on_class=bool(row.get("is_method_on_class", False)),
        returns_bool_or_void=bool(row.get("returns_bool_or_void", False)),
        call_has_null_cmp_arg=bool(row.get("call_has_null_cmp_arg", False)),
        clears_single_quote=bool(row.get("clears_single_quote", False)),
        clears_double_quote=bool(row.get("clears_double_quote", False)),
        clears_angle_brackets=bool(row.get("clears_angle_brackets", False)),
        clears_shell_meta=bool(row.get("clears_shell_meta", False)),
        clears_path_sep=bool(row.get("clears_path_sep", False)),
        clears_crlf=bool(row.get("clears_crlf", False)),
        clears_non_alnum=bool(row.get("clears_non_alnum", False)),
        param_to_ret_taint_preserved=bool(row.get("param_to_ret_taint_preserved", False)),
        param_to_ret_sanitized=bool(row.get("param_to_ret_sanitized", False)),
        param_typestate_out_set=bool(row.get("param_typestate_out_set", False)),
        body_has_regex_or_replace=bool(row.get("body_has_regex_or_replace", False)),
        body_has_alloc_ret=bool(row.get("body_has_alloc_ret", False)),
        label=lbl,
        is_hard_negative=(lbl == mnet2.CLS_NONE),
    )


def build_synthetic_structural_api_dataset(
    seed: int, split: str, scale: float = 1.0
) -> List[ApiV3Example]:
    """
    Generates general-purpose structural/graph/contract examples covering all
    combinations of buckets 512..591 with realistic AND completely obfuscated
    names, plus explicit hard negatives (e.g. direct_sink + http_caller/ext_source
    must NEVER be classified as FRAMEWORK_SINK_WRAPPER).
    """
    rng = random.Random(seed ^ (0xA11 if split == "train" else 0xB22))
    out: List[ApiV3Example] = []
    langs = mnet2.SYS_LANGS

    def n(base: int) -> int:
        return max(12, int(round(base * scale)))

    # Helper to choose either realistic or obfuscated name
    def pick_name(real_pool: Sequence[str], is_method: bool, force_obf: bool = False) -> Tuple[str, str, str, bool]:
        if force_obf or rng.random() < 0.65:
            rraw, rtype = _rand_obf_recv(rng, split, is_method)
            return _rand_obf_ident(rng, split), rraw, rtype, True
        name = rng.choice(real_pool)
        rraw = rng.choice(["engine", "core", "store", "ctx", "mgr", "repo", "svc"]) if is_method else ""
        rtype = rraw.capitalize() if rraw and rng.random() < 0.5 else ""
        return name, rraw, rtype, False

    # -------------------------------------------------------------------------
    # 1. Class 24: ASSERTION_GUARD
    # -------------------------------------------------------------------------
    assert_names = (
        ["check_invariant", "must_hold", "ensure_valid", "verify_state", "require_nonnull", "dbg_assert", "contract_check", "panic_unless"]
        if split == "train"
        else ["enforce_cond", "guard_nonnull", "expect_true", "fatal_check", "assert_ptr", "invariant_ok"]
    )
    for _ in range(n(750)):
        lang = rng.choice(langs)
        is_mac = (lang in ("c", "cpp", "rust") and rng.random() < 0.60)
        indeg = rng.choice([0, 1, 2, 4, 8, 16, 36]) if is_mac else rng.choice([1, 2, 4, 8, 16, 36])
        ncmp = rng.random() < 0.72
        cname, rraw, rtype, is_obf = pick_name(assert_names, False)
        out.append(
            ApiV3Example(
                callsite=mnet2.CallsiteExample(cname, rraw, rtype, rng.choice([1, 2]), lang),
                has_repo_graph_context=True,
                in_degree=indeg,
                out_degree=rng.choice([0, 1, 2]),
                ret_used_sites=0,
                null_check_ratio=0.0,
                in_condition_ratio=rng.choice([0.0, 0.0, 0.05]),
                const_arg_ratio=rng.choice([0.0, 0.1, 0.25]),
                tainted_arg_ratio=0.0,
                has_body=True,
                is_macro_def=is_mac,
                body_has_noreturn_on_param_guard=True,
                body_has_direct_sink=False,
                body_has_external_source=False,
                body_has_loop=False,
                body_has_branch=True,
                body_lines=rng.randint(1, 14),
                is_recursive=False,
                has_http_caller=rng.random() < 0.25,
                has_internal_caller=indeg >= 1,
                is_method_on_class=False,
                returns_bool_or_void=True,
                call_has_null_cmp_arg=ncmp,
                param_typestate_out_set=ncmp or rng.random() < 0.6,
                label=CLS_ASSERTION_GUARD,
                is_obfuscated=is_obf,
                sample_weight=1.4,
            )
        )
    # Also macros with call_has_null_cmp_arg + in_degree >= 2 even when body noreturn wasn't parsed (bucket 586)
    for _ in range(n(180)):
        lang = rng.choice(["c", "cpp"])
        indeg = rng.choice([2, 4, 8, 16, 32])
        cname, rraw, rtype, is_obf = pick_name(assert_names, False)
        out.append(
            ApiV3Example(
                callsite=mnet2.CallsiteExample(cname, rraw, rtype, 1, lang),
                has_repo_graph_context=True,
                in_degree=indeg,
                out_degree=rng.choice([0, 1]),
                has_body=rng.random() < 0.5,
                is_macro_def=True,
                body_has_noreturn_on_param_guard=rng.random() < 0.5,
                body_has_branch=True,
                body_lines=rng.randint(1, 5),
                has_internal_caller=True,
                returns_bool_or_void=True,
                call_has_null_cmp_arg=True,
                param_typestate_out_set=True,
                label=CLS_ASSERTION_GUARD,
                is_obfuscated=is_obf,
                sample_weight=1.4,
            )
        )

    # -------------------------------------------------------------------------
    # 2. Class 25: FRAMEWORK_SINK_WRAPPER (internal library sink primitive, NO http caller, NO ext source!)
    # -------------------------------------------------------------------------
    wrapper_names = (
        ["execute_internal", "run_sql", "exec_query", "open_storage", "write_file", "render_block", "spawn_worker", "eval_expr", "send_request", "query_rows"]
        if split == "train"
        else ["dispatch_sql", "perform_query", "exec_backend", "load_template", "invoke_cmd", "read_disk"]
    )
    for _ in range(n(850)):
        lang = rng.choice(langs)
        mode = rng.choice(["internal_called", "internal_called", "uncalled_method", "const_internal"])
        is_method = (mode == "uncalled_method") or (rng.random() < 0.65)
        if mode == "uncalled_method":
            indeg = 0
            int_caller = False
            const_r = 0.0
            taint_r = 0.0
        elif mode == "const_internal":
            indeg = rng.choice([1, 2, 4, 8, 16])
            int_caller = True
            const_r = rng.choice([0.75, 0.85, 1.0])
            taint_r = 0.0
        else:
            indeg = rng.choice([1, 2, 4, 8, 16, 32])
            int_caller = True
            const_r = rng.choice([0.0, 0.25, 0.50, 0.80])
            taint_r = rng.choice([0.0, 0.0, 0.0, 0.10])

        # Include realistic ret_used_sites so FRAMEWORK_SINK_WRAPPER beats NONNULL_CONTRACT when direct_sink is set
        r_used = rng.choice([0, 0, 1, 2, 4, 6]) if indeg >= 2 else 0
        nc_r = rng.choice([0.0, 0.1, 0.4]) if r_used > 0 else 0.0
        cname, rraw, rtype, is_obf = pick_name(wrapper_names, is_method)
        sink_tpl = rng.choice(["sql", "html", "bash", "url", "none", "none"])
        out.append(
            ApiV3Example(
                callsite=mnet2.CallsiteExample(
                    cname, rraw, rtype, rng.choice([1, 2, 3]), lang,
                    has_sql_tpl=(sink_tpl == "sql"),
                    has_html_tpl=(sink_tpl == "html"),
                    has_bash_tpl=(sink_tpl == "bash"),
                    has_url_arg=(sink_tpl == "url"),
                ),
                has_repo_graph_context=True,
                in_degree=indeg,
                out_degree=rng.choice([1, 2, 4, 8]),
                ret_used_sites=r_used,
                null_check_ratio=nc_r,
                in_condition_ratio=0.0,
                const_arg_ratio=const_r,
                tainted_arg_ratio=taint_r,
                has_body=True,
                is_macro_def=False,
                body_has_noreturn_on_param_guard=False,
                body_has_direct_sink=True,
                body_has_external_source=False,
                body_has_loop=rng.random() < 0.35,
                body_has_branch=rng.random() < 0.70,
                body_lines=rng.randint(5, 55),
                is_recursive=rng.random() < 0.05,
                has_http_caller=False,
                has_internal_caller=int_caller,
                is_method_on_class=is_method,
                returns_bool_or_void=rng.random() < 0.35,
                call_has_null_cmp_arg=False,
                label=CLS_FRAMEWORK_SINK_WRAPPER,
                is_obfuscated=is_obf,
                sample_weight=1.5,
            )
        )

    # -------------------------------------------------------------------------
    # 3. CRITICAL HARD NEGATIVES AGAINST FRAMEWORK_SINK_WRAPPER:
    #    direct_sink && (body_has_external_source || has_http_caller) -> MUST be SINK_*, NEVER 25!
    # -------------------------------------------------------------------------
    sink_specs = [
        (mnet2.CLS_SINK_SQLI, ["query_users", "run_sql", "exec_select", "db_query"], True, False, False, False, True),
        (mnet2.CLS_SINK_CMDI, ["run_shell", "exec_cmd", "spawn_proc", "system_call"], False, False, True, False, True),
        (mnet2.CLS_SINK_XSS, ["render_view", "write_html", "send_markup", "output_page"], False, True, False, False, True),
        (mnet2.CLS_SINK_SSRF, ["fetch_remote", "proxy_url", "http_get", "download_url"], False, False, False, True, True),
        (mnet2.CLS_SINK_PATH, ["read_upload", "open_file", "serve_asset", "delete_file"], False, False, False, False, False),
        (mnet2.CLS_SINK_CODEI, ["eval_script", "exec_code", "run_dynamic", "load_module"], False, False, False, False, False),
    ]
    for _ in range(n(720)):
        lang = rng.choice(langs)
        s_cls, s_names, is_sql, is_html, is_bash, is_url, can_obf = rng.choice(sink_specs)
        has_ext = rng.random() < 0.60
        has_http = (not has_ext) or (rng.random() < 0.60)
        indeg = rng.choice([0, 1, 2, 4, 8])
        is_method = rng.random() < 0.50
        # Obfuscate template/URL-distinguishable sinks 65% of the time; keep lexical cues on flagless path/codei sinks
        if can_obf:
            cname, rraw, rtype, is_obf = pick_name(s_names, is_method, force_obf=(rng.random() < 0.65))
        else:
            cname = rng.choice(s_names)
            rraw = rng.choice(["fs", "file", "vm", "script"]) if is_method else ""
            rtype = rraw.capitalize() if rraw else ""
            is_obf = False
        out.append(
            ApiV3Example(
                callsite=mnet2.CallsiteExample(
                    cname, rraw, rtype, rng.choice([1, 2, 3]), lang,
                    has_sql_tpl=is_sql,
                    has_html_tpl=is_html,
                    has_bash_tpl=is_bash,
                    has_url_arg=is_url,
                ),
                has_repo_graph_context=True,
                in_degree=indeg,
                out_degree=rng.choice([1, 3, 6]),
                ret_used_sites=rng.choice([0, 1, 2]),
                null_check_ratio=0.0,
                const_arg_ratio=rng.choice([0.0, 0.1]),
                tainted_arg_ratio=rng.choice([0.35, 0.60, 0.85, 1.0]),
                has_body=True,
                body_has_direct_sink=True,
                body_has_external_source=has_ext,
                body_has_loop=rng.random() < 0.25,
                body_has_branch=rng.random() < 0.65,
                body_lines=rng.randint(6, 48),
                has_http_caller=has_http,
                has_internal_caller=indeg >= 1,
                is_method_on_class=is_method,
                returns_bool_or_void=rng.random() < 0.4,
                label=s_cls,
                is_hard_negative=True,
                is_obfuscated=is_obf,
                sample_weight=2.2,
            )
        )

    # -------------------------------------------------------------------------
    # 4. Class 26: NULLABLE_CONTRACT (ret_used_sites >= 4 && null_check_ratio >= 0.70)
    # -------------------------------------------------------------------------
    nullable_names = (
        ["find_entry", "lookup_key", "get_node", "fetch_item", "search_bucket", "resolve_slot", "try_parse"]
        if split == "train"
        else ["locate_record", "peek_slot", "find_member", "probe_table", "get_optional"]
    )
    for _ in range(n(750)):
        lang = rng.choice(langs)
        r_used = rng.choice([4, 5, 6, 8, 12, 20, 35])
        indeg = r_used + rng.choice([0, 1, 3, 6])
        nc_ratio = rng.uniform(0.70, 1.0)
        is_method = rng.random() < 0.45
        cname, rraw, rtype, is_obf = pick_name(nullable_names, is_method)
        out.append(
            ApiV3Example(
                callsite=mnet2.CallsiteExample(cname, rraw, rtype, rng.choice([1, 2]), lang),
                has_repo_graph_context=True,
                in_degree=indeg,
                out_degree=rng.choice([0, 1, 3, 6]),
                ret_used_sites=r_used,
                null_check_ratio=nc_ratio,
                in_condition_ratio=rng.uniform(0.0, 0.20),
                const_arg_ratio=rng.uniform(0.0, 0.40),
                tainted_arg_ratio=0.0,
                has_body=True,
                body_has_loop=rng.random() < 0.45,
                body_has_branch=True,
                body_lines=rng.randint(5, 45),
                has_http_caller=rng.random() < 0.25,
                has_internal_caller=True,
                is_method_on_class=is_method,
                returns_bool_or_void=False,
                body_has_alloc_ret=rng.random() < 0.20,
                label=CLS_NULLABLE_CONTRACT,
                is_obfuscated=is_obf,
                sample_weight=1.4,
            )
        )

    # -------------------------------------------------------------------------
    # 5. Class 27: NONNULL_CONTRACT (ret_used_sites >= 4 && null_check_ratio < 0.15)
    # -------------------------------------------------------------------------
    nonnull_names = (
        ["create_obj", "alloc_buf", "new_entry", "get_instance", "build_frame", "make_node", "dup_str"]
        if split == "train"
        else ["init_block", "spawn_node", "construct_ctx", "alloc_slot", "clone_entry"]
    )
    for _ in range(n(750)):
        lang = rng.choice(langs)
        r_used = rng.choice([4, 5, 6, 8, 12, 24, 40])
        indeg = r_used + rng.choice([0, 1, 4, 8])
        nc_ratio = 0.0 if rng.random() < 0.68 else rng.uniform(0.01, 0.14)
        is_method = rng.random() < 0.45
        cname, rraw, rtype, is_obf = pick_name(nonnull_names, is_method)
        out.append(
            ApiV3Example(
                callsite=mnet2.CallsiteExample(cname, rraw, rtype, rng.choice([0, 1, 2]), lang),
                has_repo_graph_context=True,
                in_degree=indeg,
                out_degree=rng.choice([0, 1, 3, 6]),
                ret_used_sites=r_used,
                null_check_ratio=nc_ratio,
                in_condition_ratio=rng.uniform(0.0, 0.15),
                const_arg_ratio=rng.uniform(0.0, 0.50),
                tainted_arg_ratio=0.0,
                has_body=True,
                body_has_loop=rng.random() < 0.30,
                body_has_branch=rng.random() < 0.65,
                body_lines=rng.randint(4, 42),
                has_http_caller=rng.random() < 0.25,
                has_internal_caller=True,
                is_method_on_class=is_method,
                returns_bool_or_void=False,
                body_has_alloc_ret=rng.random() < 0.55,
                label=CLS_NONNULL_CONTRACT,
                is_obfuscated=is_obf,
                sample_weight=1.4,
            )
        )

    # -------------------------------------------------------------------------
    # 6. Structural Sanitizers (obfuscated & real names) via Charset Lattice buckets 560..584
    # -------------------------------------------------------------------------
    san_configs = [
        (mnet2.CLS_SAN_HTML, {"clears_angle_brackets": True, "clears_double_quote": True}),
        (mnet2.CLS_SAN_SQL, {"clears_single_quote": True}),
        (mnet2.CLS_SAN_SHELL, {"clears_shell_meta": True}),
        (mnet2.CLS_SAN_PATH, {"clears_path_sep": True}),
        (mnet2.CLS_SAN_URL, {"clears_crlf": True}),
        (mnet2.CLS_SAN_STRICT, {"clears_non_alnum": True}),
    ]
    for s_cls, kw in san_configs:
        for _ in range(n(180)):
            lang = rng.choice(langs)
            indeg = rng.choice([1, 2, 4, 8, 16])
            r_used = rng.choice([0, 1, 2, 4, 6])  # verify sanitizer overrides NONNULL_CONTRACT!
            is_method = rng.random() < 0.40
            cname, rraw, rtype, is_obf = pick_name(["transform_val", "clean_text", "norm_str"], is_method, force_obf=True)
            out.append(
                ApiV3Example(
                    callsite=mnet2.CallsiteExample(cname, rraw, rtype, rng.choice([1, 2]), lang),
                    has_repo_graph_context=True,
                    in_degree=indeg,
                    out_degree=rng.choice([1, 2, 3]),
                    ret_used_sites=r_used,
                    null_check_ratio=0.0,
                    has_body=True,
                    body_has_direct_sink=False,
                    body_has_branch=rng.random() < 0.5,
                    body_lines=rng.randint(3, 25),
                    has_internal_caller=True,
                    is_method_on_class=is_method,
                    returns_bool_or_void=False,
                    param_to_ret_sanitized=True,
                    body_has_regex_or_replace=rng.random() < 0.75,
                    label=s_cls,
                    is_obfuscated=is_obf,
                    sample_weight=1.5,
                    **kw,
                )
            )

    # -------------------------------------------------------------------------
    # 7. Structural GUARD_PRED (bucket 585: in_cond>=0.50 && returns_bool_or_void && !direct_sink && !noreturn)
    # -------------------------------------------------------------------------
    for _ in range(n(240)):
        lang = rng.choice(langs)
        indeg = rng.choice([2, 4, 8, 16])
        is_method = rng.random() < 0.45
        cname, rraw, rtype, is_obf = pick_name(["check_fmt", "is_allowed", "matches_rule"], is_method, force_obf=(rng.random() < 0.75))
        out.append(
            ApiV3Example(
                callsite=mnet2.CallsiteExample(cname, rraw, rtype, rng.choice([1, 2]), lang, is_in_condition=True),
                has_repo_graph_context=True,
                in_degree=indeg,
                out_degree=rng.choice([0, 1, 2]),
                ret_used_sites=0,
                in_condition_ratio=rng.uniform(0.50, 1.0),
                has_body=True,
                body_has_noreturn_on_param_guard=False,
                body_has_direct_sink=False,
                body_has_branch=True,
                body_lines=rng.randint(2, 22),
                has_internal_caller=True,
                is_method_on_class=is_method,
                returns_bool_or_void=True,
                body_has_regex_or_replace=rng.random() < 0.5,
                label=mnet2.CLS_GUARD_PRED,
                is_obfuscated=is_obf,
                sample_weight=1.4,
            )
        )

    # -------------------------------------------------------------------------
    # 8. Repo-Context Neutral Hard Negatives -> NONE (0)
    #    - Normal internal helpers (ret_used < 3 OR ambiguous null_check_ratio in [0.20, 0.60])
    #    - Void helpers with branches but NO noreturn guard (must NOT be ASSERTION_GUARD!)
    # -------------------------------------------------------------------------
    neutral_names = (
        ["compute_total", "format_label", "update_stats", "sync_state", "merge_items", "sort_entries", "calc_hash", "advance_cursor"]
        if split == "train"
        else ["tally_scores", "pack_header", "rebalance_tree", "flush_metrics", "rotate_ring"]
    )
    for _ in range(n(1100)):
        lang = rng.choice(langs)
        indeg = rng.choice([0, 1, 2, 4, 8, 16])
        ambiguous_ret = rng.random() < 0.40
        if ambiguous_ret:
            r_used = rng.choice([4, 5, 6, 8, 12])
            nc_ratio = rng.uniform(0.22, 0.62)  # strictly between 0.15 and 0.70!
            ret_bv = False
        else:
            r_used = rng.choice([0, 1, 2])
            nc_ratio = rng.choice([0.0, 0.5, 1.0]) if r_used > 0 else 0.0
            ret_bv = rng.random() < 0.45
        is_method = rng.random() < 0.50
        cname, rraw, rtype, is_obf = pick_name(neutral_names, is_method)
        out.append(
            ApiV3Example(
                callsite=mnet2.CallsiteExample(cname, rraw, rtype, rng.choice([0, 1, 2, 3]), lang),
                has_repo_graph_context=True,
                in_degree=indeg,
                out_degree=rng.choice([0, 1, 3, 8]),
                ret_used_sites=r_used,
                null_check_ratio=nc_ratio,
                in_condition_ratio=rng.uniform(0.0, 0.20),
                const_arg_ratio=rng.uniform(0.0, 0.60),
                tainted_arg_ratio=0.0,
                has_body=True,
                is_macro_def=False,
                body_has_noreturn_on_param_guard=False,
                body_has_direct_sink=False,
                body_has_external_source=False,
                body_has_loop=rng.random() < 0.40,
                body_has_branch=rng.random() < 0.75,
                body_lines=rng.randint(3, 60),
                is_recursive=rng.random() < 0.08,
                has_http_caller=rng.random() < 0.20,
                has_internal_caller=indeg >= 1,
                is_method_on_class=is_method,
                returns_bool_or_void=ret_bv,
                call_has_null_cmp_arg=rng.random() < 0.10,
                label=mnet2.CLS_NONE,
                is_hard_negative=True,
                is_obfuscated=is_obf,
                sample_weight=1.8,
            )
        )

    # -------------------------------------------------------------------------
    # 9. External-Callsite Hard Negatives (bucket 512 == 0) whose names look like
    #    assertions / factories / lookups -> MUST NOT predict 24..27 when 512 == 0!
    # -------------------------------------------------------------------------
    for _ in range(n(250)):
        lang = rng.choice(langs)
        cname = rng.choice(assert_names + nullable_names + nonnull_names)
        rraw = rng.choice(["", "core", "store", "ctx", "mgr"])
        out.append(
            ApiV3Example(
                callsite=mnet2.CallsiteExample(cname, rraw, "", rng.choice([0, 1, 2]), lang),
                has_repo_graph_context=False,
                label=mnet2.CLS_NONE,
                is_hard_negative=True,
                sample_weight=2.0,
            )
        )

    return out


# =============================================================================
# MODEL 2: `config_secret_v3.mnet` (256 -> 32 ReLU -> 3)
# =============================================================================

SECRET_KEY_TOKENS = {
    "secret", "password", "passwd", "pwd", "token", "apikey", "key", "credential",
    "cred", "credentials", "private", "signing", "auth", "jwt", "bearer", "pat",
    "webhook", "dsn", "salt", "passphrase", "cert", "access", "client", "oauth",
    "master", "encryption", "hmac", "pepper", "session", "refresh",
}

SECRET_NOUN_TOKENS = {
    "secret", "password", "passwd", "pwd", "token", "apikey", "key", "credential",
    "cred", "private", "signing", "jwt", "pat", "passphrase", "hmac", "salt",
}

NON_SECRET_KEY_TOKENS = {
    "public", "pub", "name", "type", "mode", "format", "version", "label", "title",
    "description", "desc", "path", "file", "dir", "host", "port", "region", "env",
    "checksum", "sha256", "sha1", "sha512", "md5", "integrity", "commit", "revision",
    "etag", "digest", "hash", "license", "author", "homepage", "repo", "url",
    "locale", "lang", "message", "error", "hint", "help", "placeholder", "example",
    "encoding", "charset", "algorithm", "alg", "cipher", "protocol", "scheme",
    "command", "cmd", "flag", "flags", "option", "arg", "category", "group",
    "status", "state", "level", "severity", "prefix", "suffix", "header", "cookie",
}


@dataclass(frozen=True)
class ConfigExample:
    section: str
    key: str
    value: str
    repo_key_freq: int = 1
    repo_all_upper_ratio: float = 0.0
    repo_mean_entropy: float = 0.0
    entropy_zscore: float = 0.0
    repo_unique_ratio: float = 1.0
    label: int = CFG_BENIGN
    is_obfuscated_key: bool = False
    is_enum_schema: bool = False
    sample_weight: float = 1.0


def cfg_feat_bucket(tag: str, val: str) -> int:
    return mnet2.fnv1a_32(f"{tag}:{val}".encode("utf-8")) % CFG_LEX_DIM


def _is_hex_string_ge16(v: str) -> bool:
    if len(v) < 16:
        return False
    return all(c in "0123456789abcdefABCDEF" for c in v)


def _is_base64_or_token_shape(v: str, ent: float, has_u: bool, has_l: bool, has_d: bool, has_s: bool) -> bool:
    if len(v) < 20:
        return False
    if not all(c.isascii() and (c.isalnum() or c in "-_+/=") for c in v):
        return False
    char_classes = int(has_u) + int(has_l) + int(has_d) + int(has_s)
    return char_classes >= 3 or ent >= 3.8


def _has_prefix_delim_high_entropy(v: str) -> bool:
    """Bit-exact mirror of `has_prefix_delim_high_entropy` in `crates/maple-lower/src/mnet.rs`."""
    b = v.encode("utf-8")
    n = len(b)
    if n < 19 or any(c.isspace() for c in v):
        return False
    max_pos = min(max(n - 17, 0), 12)
    for pos in range(2, max_pos + 1):
        if b[pos] not in (ord("_"), ord("-"), ord(":")):
            continue
        prefix = b[:pos]
        if not (chr(prefix[0]).isascii() and chr(prefix[0]).isalpha()):
            continue
        if not all((chr(x).isascii() and chr(x).isalnum()) or x == ord("_") for x in prefix):
            continue
        try:
            suffix = b[pos + 1 :].decode("utf-8")
        except UnicodeDecodeError:
            continue
        if len(suffix) < 16:
            continue
        sb = suffix.encode("utf-8")
        s_all_upper = all((ord("A") <= x <= ord("Z")) or x == ord("_") for x in sb)
        s_all_lower = all((ord("a") <= x <= ord("z")) or x in (ord("_"), ord("-")) for x in sb)
        if (not s_all_upper) and (not s_all_lower) and mfg.shannon_entropy(suffix) >= 3.3:
            return True
    return False


def _has_template_or_env_marker(v: str) -> bool:
    """Bit-exact mirror of `has_template_or_env_marker` in `crates/maple-lower/src/mnet.rs`."""
    trimmed = v.strip()
    if "${" in trimmed or "{{" in trimmed or "%s" in trimmed:
        return True
    if len(trimmed) >= 2 and trimmed[0] == "$" and trimmed[1].isascii() and trimmed[1].isalpha():
        return True
    if len(trimmed) >= 3 and trimmed[0] == "<" and trimmed[-1] == ">":
        return True
    lower = trimmed.lower()
    return (
        lower.startswith("env:")
        or lower.startswith("vault:")
        or lower.startswith("arn:")
        or lower.startswith("ssm:")
    )


def _is_single_dictionary_shape(v: str) -> bool:
    """Bit-exact mirror of `is_single_dictionary_shape` in `crates/maple-lower/src/mnet.rs`."""
    return bool(v) and len(v) <= 16 and all(c.isascii() and c.isalpha() for c in v)


def _is_all_lower_alpha_or_underscore_v3(v: str) -> bool:
    """Bit-exact mirror of `is_all_lower_alpha_or_underscore` in `crates/maple-lower/src/mnet.rs`."""
    if not v:
        return False
    has_lower = any("a" <= c <= "z" for c in v)
    return has_lower and all(("a" <= c <= "z") or c in ("_", "-") for c in v)


def extract_config_v3_features(ex: ConfigExample) -> List[int]:
    """
    Bit-exact `MNET0003` Config/Secret feature extractor (`input_dim = 256`),
    matching `crates/maple-lower/src/mnet.rs::extract_config_secret_features` bit-for-bit:
      - Buckets 0..128:   fnv1a_32("kt:{tok}") % 128 and fnv1a_32("ks:{tok}") % 128
      - Buckets 128..184: Entropy, repo distributional stats, value/key shape, length, interactions
    """
    buckets = set()
    key_toks = mnet2.split_ident(ex.key)
    for tok in key_toks:
        buckets.add(cfg_feat_bucket("kt", tok))
    for tok in mnet2.split_ident(ex.section):
        buckets.add(cfg_feat_bucket("ks", tok))

    v = ex.value
    vlen = len(v.encode("utf-8"))
    ent = mfg.shannon_entropy(v)

    # 128..135: Shannon entropy
    if ent < 1.8:
        buckets.add(128)
    if ent >= 2.0:
        buckets.add(129)
    if ent >= 2.5:
        buckets.add(130)
    if ent >= 3.0:
        buckets.add(131)
    if ent >= 3.5:
        buckets.add(132)
    if ent >= 4.0:
        buckets.add(133)
    if ent >= 4.5:
        buckets.add(134)
    if ent >= 5.0:
        buckets.add(135)

    # 136..141: repo_key_freq
    freq = ex.repo_key_freq
    if freq == 1:
        buckets.add(136)
    if freq >= 2:
        buckets.add(137)
    if freq >= 5:
        buckets.add(138)
    if freq >= 15:
        buckets.add(139)
    if freq >= 50:
        buckets.add(140)
    if freq >= 100:
        buckets.add(141)

    # 142..151: repo distribution & z-score (142..149 gated on freq>=5, 150..151 on freq>=1)
    if freq >= 5:
        if ex.repo_all_upper_ratio >= 0.50:
            buckets.add(142)
        if ex.repo_all_upper_ratio >= 0.80:
            buckets.add(143)
        if ex.repo_all_upper_ratio >= 0.95:
            buckets.add(144)
        if ex.repo_mean_entropy < 3.4:
            buckets.add(145)
        if ex.entropy_zscore >= 1.5:
            buckets.add(146)
        if ex.entropy_zscore >= 2.5:
            buckets.add(147)
        if ex.entropy_zscore >= 3.5:
            buckets.add(148)
        if ex.entropy_zscore <= 0.5:
            buckets.add(149)
    if freq >= 1:
        if ex.repo_unique_ratio <= 0.30:
            buckets.add(150)
        if ex.repo_unique_ratio >= 0.85:
            buckets.add(151)

    # 152..167: lexical & charset shape features
    all_upper = mfg.is_all_upper_alpha_or_underscore(v)
    all_lower = _is_all_lower_alpha_or_underscore_v3(v)
    has_upper = any("A" <= c <= "Z" for c in v)
    has_lower = any("a" <= c <= "z" for c in v)
    has_digit = any("0" <= c <= "9" for c in v)
    has_symbol = any(c.isascii() and not c.isalnum() and not c.isspace() for c in v)
    mixed_case_digit = has_upper and has_lower and has_digit
    hex_ge16 = _is_hex_string_ge16(v)
    b64_token = _is_base64_or_token_shape(v, ent, has_upper, has_lower, has_digit, has_symbol)
    prefix_high_ent = _has_prefix_delim_high_entropy(v)
    template_ref = _has_template_or_env_marker(v)
    has_ws = any(c.isspace() for c in v)
    single_dict = _is_single_dictionary_shape(v)
    compound_sec_key = len(key_toks) >= 2
    bare_key = len(key_toks) == 1
    pem_hdr = ("-----BEGIN" in v) and ("PRIVATE KEY" in v)

    if all_upper:
        buckets.add(152)
    if all_lower:
        buckets.add(153)
    if has_upper:
        buckets.add(154)
    if has_lower:
        buckets.add(155)
    if has_digit:
        buckets.add(156)
    if has_symbol:
        buckets.add(157)
    if mixed_case_digit:
        buckets.add(158)
    if hex_ge16:
        buckets.add(159)
    if b64_token:
        buckets.add(160)
    if prefix_high_ent:
        buckets.add(161)
    if template_ref:
        buckets.add(162)
    if has_ws:
        buckets.add(163)
    if single_dict:
        buckets.add(164)
    if compound_sec_key:
        buckets.add(165)
    if bare_key:
        buckets.add(166)
    if pem_hdr:
        buckets.add(167)

    # 168..174: length
    if vlen < 8:
        buckets.add(168)
    if vlen >= 8:
        buckets.add(169)
    if vlen >= 12:
        buckets.add(170)
    if vlen >= 16:
        buckets.add(171)
    if vlen >= 24:
        buckets.add(172)
    if vlen >= 32:
        buckets.add(173)
    if vlen >= 48:
        buckets.add(174)

    # 175..183: exact pairwise interactions
    if all_upper and freq >= 5 and ex.repo_all_upper_ratio >= 0.80:
        buckets.add(175)
    if all_upper and bare_key and (not has_digit):
        buckets.add(176)
    if mixed_case_digit and vlen >= 16 and ent >= 3.5:
        buckets.add(177)
    if compound_sec_key and vlen >= 12 and (not template_ref) and (not all_upper):
        buckets.add(178)
    if ex.entropy_zscore >= 2.5 and ent >= 3.5 and vlen >= 16:
        buckets.add(179)
    if single_dict and bare_key and ent < 3.5:
        buckets.add(180)
    if prefix_high_ent and (not template_ref):
        buckets.add(181)
    if pem_hdr:
        buckets.add(182)
    if hex_ge16 and ent >= 3.0:
        buckets.add(183)

    return sorted(buckets)


def _rand_token(rng: random.Random, length: int, alphabet: str) -> str:
    return "".join(rng.choice(alphabet) for _ in range(length))


def _rand_mixed_secret(rng: random.Random, length: int) -> str:
    """Generates a realistic high-entropy mixed-case+digit token."""
    alnum = string.ascii_letters + string.digits
    min_ent = min(3.6, math.log2(max(length, 2)) - 0.12)
    for _ in range(256):
        tok = _rand_token(rng, length, alnum)
        if (
            any(c.isupper() for c in tok)
            and any(c.islower() for c in tok)
            and any(c.isdigit() for c in tok)
            and mfg.shannon_entropy(tok) >= min_ent
        ):
            return tok
    return "Ab3" + _rand_token(rng, max(length - 3, 1), alnum)


def _rand_hex_secret(rng: random.Random, length: int) -> str:
    hexchars = "0123456789abcdef"
    min_ent = min(3.2, math.log2(min(max(length, 2), 16)) - 0.15)
    for _ in range(256):
        tok = _rand_token(rng, length, hexchars)
        if mfg.shannon_entropy(tok) >= min_ent and any(c.isdigit() for c in tok) and any(c.isalpha() for c in tok):
            return tok
    return "a1b2c3d4" + _rand_token(rng, max(length - 8, 1), hexchars)


def build_synthetic_config_dataset(
    seed: int,
    split: str,
    scale: float = 1.0,
    mined_high_freq_keys: Optional[Sequence[Tuple[str, int, float, float, float, float]]] = None,
) -> List[ConfigExample]:
    """
    Generates general-purpose config/schema, hardcoded-secret, and placeholder-ref
    examples with strictly disjoint train/val key & enum vocabularies and obfuscated keys.
    """
    rng = random.Random(seed ^ (0xC01 if split == "train" else 0xD02))
    out: List[ConfigExample] = []

    def n(base: int) -> int:
        return max(15, int(round(base * scale)))

    if split == "train":
        bare_keys = ["token", "key", "secret", "auth", "flag", "mode", "type", "name", "option", "kind", "scope", "role", "const", "command", "target", "field"]
        compound_secret_keys = [
            "api_key", "api_secret", "db_password", "database_password", "jwt_secret",
            "oauth_token", "client_secret", "signing_key", "private_key", "access_token",
            "auth_token", "webhook_secret", "session_secret", "encryption_key",
            "master_password", "smtp_password", "redis_password", "stripe_secret",
            "service_token", "bearer_token", "hmac_key", "app_secret", "bot_token",
            "admin_passwd", "vault_token", "storage_key", "refresh_token",
        ]
        benign_hash_keys = ["sha256", "checksum", "integrity", "commit_sha", "git_commit", "build_hash", "content_digest", "file_md5", "etag", "revision_id"]
        enum_words = [
            "READONLY", "WRITEBACK", "STRICT_MODE", "ENABLED", "DISABLED", "ASCENDING",
            "DESCENDING", "OPTIONAL", "REQUIRED", "EXCLUSIVE", "INCLUSIVE", "BLOCKING",
            "ASYNC_IO", "KEEPALIVE", "OVERWRITE", "PRESERVE", "TRUNCATE", "APPEND_ONLY",
            "NO_CACHE", "FORCE_SYNC", "AUTO_RETRY", "PRIMARY_KEY", "FOREIGN_KEY",
            "FULL_SCAN", "INDEX_ONLY", "WITH_SCORES", "BY_SCORE", "BY_LEX", "LIMIT_OFFSET",
            "UNORDERED", "SORTED_SET", "HASH_MAP", "STREAM_ID", "DEFAULT_POLICY",
        ]
        sections = ["app", "database", "auth", "security", "service", "config", "server", "schema", "commands", "deploy", "env", ""]
        prefixes = ["sk_live", "sk_prod", "rk_live", "ghp", "gho", "glpat", "xoxb", "xoxp", "ak", "pat", "tok", "sec", "key", "whsec"]
    else:
        bare_keys = ["token", "key", "secret", "directive", "clause", "modifier", "verb", "marker", "action", "state", "entry", "item"]
        compound_secret_keys = [
            "gateway_secret", "billing_api_key", "tenant_token", "edge_signing_key",
            "portal_password", "federated_secret", "canary_auth_token", "cluster_private_key",
            "worker_access_token", "broker_password", "ingest_api_key", "relay_hmac_secret",
            "mirror_oauth_token", "pipeline_secret_key", "backup_passphrase",
        ]
        benign_hash_keys = ["archive_sha256", "pkg_checksum", "asset_integrity", "head_commit", "artifact_digest", "bundle_etag"]
        enum_words = [
            "EXACT_MATCH", "PREFIX_SCAN", "RANGE_QUERY", "ATOMIC_SWAP", "DEFERRED_COMMIT",
            "SERIALIZABLE", "SNAPSHOT_ISO", "COMPACT_MODE", "VERBOSE_LOG", "PASSIVE_CHECK",
            "ACTIVE_PROBE", "ROLLING_WINDOW", "FIXED_WINDOW", "FAST_PATH", "SLOW_PATH",
            "MULTI_PART", "SINGLE_PASS", "STRICT_SCHEMA", "LOOSE_SCHEMA", "ZERO_COPY",
        ]
        sections = ["gateway", "tenant", "edge", "portal", "pipeline", "spec", "protocol", "runtime", ""]
        prefixes = ["pk_live", "tk_prod", "ap_live", "sgn", "crd", "prv", "aut", "wsk", "tkn"]

    # -------------------------------------------------------------------------
    # 1. Class 0: BENIGN_SCHEMA — Uppercase enum/protocol tokens (including under bare keys like "token", "key", "secret"!)
    # -------------------------------------------------------------------------
    for _ in range(n(900)):
        key = rng.choice(bare_keys) if rng.random() < 0.80 else f"{rng.choice(['arg', 'cmd', 'opt', 'spec'])}_{rng.choice(bare_keys)}"
        val = rng.choice(enum_words)
        if rng.random() < 0.25:
            val = val.replace("_", "")  # single ALL_UPPER word like READONLY / KEEPALIVE
        freq = rng.choice([5, 12, 25, 60, 150, 400]) if rng.random() < 0.78 else rng.choice([1, 2, 3])
        all_up_r = rng.uniform(0.80, 1.0) if freq >= 5 else 0.0
        mean_e = rng.uniform(1.8, 3.3) if freq >= 5 else 0.0
        ent = mfg.shannon_entropy(val)
        z = (ent - mean_e) / 0.45 if freq >= 5 else 0.0
        z = min(z, 0.9)
        uniq_r = rng.uniform(0.05, 0.45) if freq >= 5 else 1.0
        out.append(
            ConfigExample(
                section=rng.choice(sections),
                key=key,
                value=val,
                repo_key_freq=freq,
                repo_all_upper_ratio=all_up_r,
                repo_mean_entropy=mean_e,
                entropy_zscore=z,
                repo_unique_ratio=uniq_r,
                label=CFG_BENIGN,
                is_enum_schema=True,
                sample_weight=2.2,
            )
        )

    # Also lowercase / dictionary / paths / URLs / versions / sentences with whitespace (even on bare/secret keys)
    benign_vals = [
        "production", "development", "staging", "localhost", "utf-8", "application/json",
        "en_US", "true", "false", "enabled", "disabled", "bearer", "oauth2", "basic",
        "sha256", "rs256", "hs256", "aes-256-gcm", "tls1.3", "https://api.example.org/v2/items",
        "/etc/app/certs/server.pem", "/var/run/service.sock", "1.14.2", "^4.18.0",
        "Enter your password to sign in", "Invalid authentication token supplied",
        "Your session secret has expired", "Missing API key header in request",
    ]
    for _ in range(n(650)):
        is_obf = rng.random() < 0.25
        key = _rand_obf_ident(rng, split) if is_obf else rng.choice(bare_keys + ["host", "mode", "url", "path", "algorithm", "auth_type", "token_header", "password_label", "secret_file"])
        val = rng.choice(benign_vals)
        freq = rng.choice([1, 2, 5, 15, 50])
        out.append(
            ConfigExample(
                section=rng.choice(sections),
                key=key,
                value=val,
                repo_key_freq=freq,
                repo_all_upper_ratio=0.0,
                repo_mean_entropy=2.8 if freq >= 5 else 0.0,
                entropy_zscore=rng.uniform(-0.5, 0.4) if freq >= 5 else 0.0,
                repo_unique_ratio=rng.uniform(0.1, 0.6) if freq >= 5 else 1.0,
                label=CFG_BENIGN,
                is_obfuscated_key=is_obf,
                is_enum_schema=True,
                sample_weight=1.7,
            )
        )

    # Benign checksums / commit SHAs under non-secret hash keys
    for _ in range(n(220)):
        key = rng.choice(benign_hash_keys)
        val = _rand_hex_secret(rng, rng.choice([32, 40, 64]))
        out.append(
            ConfigExample(
                section=rng.choice(["build", "package", "release", "lock", "manifest", ""]),
                key=key,
                value=val,
                repo_key_freq=rng.choice([1, 3, 10, 40]),
                repo_all_upper_ratio=0.0,
                repo_mean_entropy=3.7,
                entropy_zscore=0.1,
                repo_unique_ratio=0.95,
                label=CFG_BENIGN,
                sample_weight=2.0,
            )
        )

    # -------------------------------------------------------------------------
    # 2. Class 1: HARDCODED_SECRET
    # -------------------------------------------------------------------------
    # 2a. Prefix-delimited high-entropy tokens (sk_live_..., ghp_..., xoxb-..., etc.)
    for _ in range(n(600)):
        is_obf = rng.random() < 0.35
        key = _rand_obf_ident(rng, split) if is_obf else rng.choice(compound_secret_keys + bare_keys[:4])
        pre = rng.choice(prefixes)
        delim = "_" if "_" in pre or rng.random() < 0.75 else "-"
        val = f"{pre}{delim}{_rand_mixed_secret(rng, rng.choice([20, 24, 32, 40]))}"
        out.append(
            ConfigExample(
                section=rng.choice(sections),
                key=key,
                value=val,
                repo_key_freq=rng.choice([1, 1, 2]),
                label=CFG_SECRET,
                is_obfuscated_key=is_obf,
                sample_weight=1.6,
            )
        )

    # 2b. Mixed-case + digit high-entropy secrets (API keys, passwords, base64/JWT tokens)
    for _ in range(n(750)):
        is_obf = rng.random() < 0.40
        key = _rand_obf_ident(rng, split) if is_obf else rng.choice(compound_secret_keys + bare_keys[:4])
        kind = rng.choice(["mixed", "b64", "jwt", "passwd"])
        if kind == "mixed":
            val = _rand_mixed_secret(rng, rng.choice([16, 20, 28, 36, 48]))
        elif kind == "b64":
            val = _rand_mixed_secret(rng, rng.choice([24, 32, 44])) + rng.choice(["=", "==", ""])
        elif kind == "jwt":
            val = f"eyJ{_rand_mixed_secret(rng, 18)}.eyJ{_rand_mixed_secret(rng, 22)}.{_rand_mixed_secret(rng, 24)}"
        else:
            syms = "!@#$%^&*-_"
            val = _rand_mixed_secret(rng, rng.choice([12, 16, 20])) + rng.choice(syms) + str(rng.randint(10, 99))
            if is_obf and len(val) < 16:
                val += _rand_mixed_secret(rng, 4)
        out.append(
            ConfigExample(
                section=rng.choice(sections),
                key=key,
                value=val,
                repo_key_freq=rng.choice([1, 1, 2]),
                label=CFG_SECRET,
                is_obfuscated_key=is_obf,
                sample_weight=1.6,
            )
        )

    # 2c. High-entropy hex secrets under compound secret keys or obfuscated keys
    for _ in range(n(350)):
        is_obf = rng.random() < 0.30
        key = _rand_obf_ident(rng, split) if is_obf else rng.choice(compound_secret_keys)
        val = _rand_hex_secret(rng, rng.choice([24, 32, 40, 64]))
        out.append(
            ConfigExample(
                section=rng.choice(sections),
                key=key,
                value=val,
                repo_key_freq=rng.choice([1, 1, 2]),
                label=CFG_SECRET,
                is_obfuscated_key=is_obf,
                sample_weight=1.6,
            )
        )

    # 2d. PEM private key headers (even under bare or obfuscated keys!)
    pem_types = ["PRIVATE KEY", "RSA PRIVATE KEY", "EC PRIVATE KEY", "OPENSSH PRIVATE KEY"]
    for _ in range(n(180)):
        is_obf = rng.random() < 0.40
        key = _rand_obf_ident(rng, split) if is_obf else rng.choice(compound_secret_keys + ["key", "pem", "cert"])
        pt = rng.choice(pem_types)
        val = f"-----BEGIN {pt}-----\n{_rand_mixed_secret(rng, 36)}\n-----END {pt}-----"
        out.append(
            ConfigExample(
                section=rng.choice(sections),
                key=key,
                value=val,
                repo_key_freq=1,
                label=CFG_SECRET,
                is_obfuscated_key=is_obf,
                sample_weight=1.8,
            )
        )

    # 2e. Anomalous high-entropy secret injected into a high-frequency enum repo key (zscore >= 2.5!)
    #     Teaches bucket 179 (`zscore>=2.5 && entropy>=3.5 && len>=16`) directly!
    hf_pool = list(mined_high_freq_keys or [])
    if not hf_pool:
        hf_pool = [(k, rng.choice([15, 50, 150]), 0.90, 2.2, 0.35, 0.25) for k in bare_keys[:6]]
    for _ in range(n(300)):
        k, freq, all_up_r, mean_e, std_e, uniq_r = rng.choice(hf_pool)
        val = _rand_mixed_secret(rng, rng.choice([24, 32, 40]))
        if rng.random() < 0.35:
            val = f"{rng.choice(prefixes)}_{val}"
        ent = mfg.shannon_entropy(val)
        z = max(2.6, (ent - mean_e) / max(std_e, 0.25))
        out.append(
            ConfigExample(
                section=rng.choice(sections),
                key=k,
                value=val,
                repo_key_freq=max(freq, 5),
                repo_all_upper_ratio=all_up_r,
                repo_mean_entropy=mean_e,
                entropy_zscore=z,
                repo_unique_ratio=uniq_r,
                label=CFG_SECRET,
                sample_weight=2.0,
            )
        )

    # -------------------------------------------------------------------------
    # 3. Class 2: PLACEHOLDER_REF (exact mnet.rs template/env/secret-ref & mask patterns)
    # -------------------------------------------------------------------------
    env_vars = (
        ["API_KEY", "DB_PASSWORD", "JWT_SECRET", "AUTH_TOKEN", "STRIPE_KEY", "CLIENT_SECRET", "SIGNING_KEY", "REDIS_PASS"]
        if split == "train"
        else ["GATEWAY_SECRET", "TENANT_TOKEN", "PORTAL_PASS", "EDGE_API_KEY", "BROKER_SECRET", "RELAY_TOKEN"]
    )
    for _ in range(n(750)):
        is_obf = rng.random() < 0.25
        key = _rand_obf_ident(rng, split) if is_obf else rng.choice(compound_secret_keys + bare_keys[:5])
        ev = rng.choice(env_vars)
        style = rng.choice([
            f"${{{ev}}}",
            f"${ev}",
            f"{{{{ {ev.lower()} }}}}",
            f"{{{{ secrets.{ev} }}}}",
            f"env:{ev}",
            f"vault:secret/data/{ev.lower()}",
            f"arn:aws:secretsmanager:us-east-1:123456789012:secret:{ev.lower()}",
            f"ssm:/prod/{ev.lower()}",
            f"<YOUR_{ev}>",
            f"<REPLACE_{ev}>",
            f"Bearer %s",
            "xxxxxxxxxxxxxxxxxxxxxxxx",
            "************************",
            "000000000000000000000000",
        ])
        out.append(
            ConfigExample(
                section=rng.choice(sections),
                key=key,
                value=style,
                repo_key_freq=rng.choice([1, 1, 2, 5]),
                label=CFG_PLACEHOLDER,
                is_obfuscated_key=is_obf,
                sample_weight=1.7,
            )
        )

    return out


# =============================================================================
# Generic Sparse-Feature INT8-Aware MLP Trainer & Quantizer
# =============================================================================


def train_mlp_numpy_generic(
    train_feats: List[List[int]],
    train_labels: List[int],
    train_weights: List[float],
    input_dim: int,
    lex_dim: int,
    num_classes: int,
    default_cls: int = 0,
    seed: int = 42,
    epochs: int = 120,
    batch_size: int = 64,
    lr_max: float = 0.012,
    lr_min: float = 0.0003,
    weight_decay: float = 5.0e-3,
    l1_w1: float = 1.5e-4,
    feat_dropout_lex: float = 0.14,
    noise_bits_lex: int = 2,
    w1_clip: float = 0.82,
    w2_clip: float = 1.75,
    focal_default_fp_gain: float = 5.5,
    extra_penalty_pairs: Optional[Sequence[Tuple[Sequence[int], Sequence[int], float]]] = None,
    n_random_bg: int = 2000,
    label_smooth: float = 0.008,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Trains `input_dim -> 32 (ReLU) -> num_classes` MLP with AdamW, cosine LR,
    L1+L2 regularization, lexical-only dropout/hash-collision noise (keeping
    zero-collision structural buckets `lex_dim..input_dim` clean!), confusion-aware
    focal weighting, and quantization-aware weight clipping.
    """
    rng = np.random.default_rng(seed)
    n_total = len(train_feats)

    X_full = np.zeros((n_total, input_dim), dtype=np.float64)
    for i, fl in enumerate(train_feats):
        if fl:
            X_full[i, fl] = 1.0
    y_full = np.array(train_labels, dtype=np.int64)
    sw_full = np.array(train_weights, dtype=np.float64)

    # Deterministic shuffled internal 10% dev split (strictly from training set)
    perm_init = rng.permutation(n_total)
    n_dev = max(int(n_total * 0.10), 250)
    dev_idx = perm_init[:n_dev]
    tr_idx = perm_init[n_dev:]

    X_dev, y_dev = X_full[dev_idx], y_full[dev_idx]
    X_tr, y_tr, sw_tr = X_full[tr_idx], y_full[tr_idx], sw_full[tr_idx]

    # Optional random lexical-bucket background default_cls samples (0..lex_dim only!)
    if n_random_bg > 0:
        X_bg = np.zeros((n_random_bg, input_dim), dtype=np.float64)
        for i in range(n_random_bg):
            k = int(rng.integers(8, min(28, lex_dim)))
            cols = rng.choice(lex_dim, size=k, replace=False)
            X_bg[i, cols] = 1.0
        y_bg = np.full(n_random_bg, default_cls, dtype=np.int64)
        w_bg = np.full(n_random_bg, 1.8, dtype=np.float64)

        X_dev_bg = np.zeros((300, input_dim), dtype=np.float64)
        for i in range(300):
            k = int(rng.integers(8, min(28, lex_dim)))
            cols = rng.choice(lex_dim, size=k, replace=False)
            X_dev_bg[i, cols] = 1.0
        X_dev_all = np.vstack([X_dev, X_dev_bg])
        y_dev_all = np.concatenate([y_dev, np.full(300, default_cls, dtype=np.int64)])

        X_all = np.vstack([X_tr, X_bg])
        y_all = np.concatenate([y_tr, y_bg])
        w_all = np.concatenate([sw_tr, w_bg])
    else:
        X_dev_all, y_dev_all = X_dev, y_dev
        X_all, y_all, w_all = X_tr, y_tr, sw_tr

    n_all = len(y_all)

    W1 = rng.standard_normal((input_dim, HIDDEN_DIM)) * 0.13
    b1 = np.full(HIDDEN_DIM, 0.04, dtype=np.float64)
    W2 = rng.standard_normal((num_classes, HIDDEN_DIM)) * 0.19
    b2 = np.zeros(num_classes, dtype=np.float64)
    b2[default_cls] = 0.8

    params = [W1, b1, W2, b2]
    m_state = [np.zeros_like(p) for p in params]
    v_state = [np.zeros_like(p) for p in params]
    beta1, beta2, eps = 0.9, 0.999, 1e-8
    step = 0

    best_score = -1e9
    best_weights = tuple(p.copy() for p in params)

    pen_specs = []
    for src_cls, dst_cls, gain in (extra_penalty_pairs or []):
        pen_specs.append(
            (np.array(src_cls, dtype=np.int64), np.array(dst_cls, dtype=np.int64), float(gain))
        )

    with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
        for epoch in range(epochs):
            cos_t = 0.5 * (1.0 + math.cos(math.pi * epoch / max(epochs - 1, 1)))
            lr = lr_min + (lr_max - lr_min) * cos_t

            perm = rng.permutation(n_all)
            for start in range(0, n_all, batch_size):
                idx = perm[start : start + batch_size]
                bs = len(idx)
                xb = X_all[idx].copy()
                yb = y_all[idx]
                wb = w_all[idx].copy()

                # Apply dropout & hash-collision noise STRICTLY to hashed lexical buckets 0..lex_dim
                if feat_dropout_lex > 0.0:
                    mask = (rng.random((bs, lex_dim)) >= feat_dropout_lex).astype(np.float64)
                    xb[:, :lex_dim] *= mask
                if noise_bits_lex > 0:
                    noise_cols = rng.integers(0, lex_dim, size=(bs, noise_bits_lex))
                    xb[np.arange(bs)[:, None], noise_cols] = 1.0

                z1 = xb @ W1 + b1
                h1 = np.maximum(z1, 0.0)
                logits = h1 @ W2.T + b2

                logits_shift = logits - np.max(logits, axis=1, keepdims=True)
                exp_l = np.exp(logits_shift)
                probs = exp_l / np.sum(exp_l, axis=1, keepdims=True)

                # Focal amplification on default_cls false positives
                def_rows = yb == default_cls
                if focal_default_fp_gain > 0.0 and np.any(def_rows):
                    p_leak = 1.0 - probs[def_rows, default_cls]
                    wb[def_rows] *= 1.0 + focal_default_fp_gain * p_leak

                # Confusion-pair focal amplification
                for src_arr, dst_arr, gain in pen_specs:
                    s_rows = np.isin(yb, src_arr)
                    if np.any(s_rows):
                        p_bad = np.sum(probs[s_rows][:, dst_arr], axis=1)
                        wb[s_rows] *= 1.0 + gain * p_bad

                target = np.full((bs, num_classes), label_smooth / num_classes, dtype=np.float64)
                target[np.arange(bs), yb] += 1.0 - label_smooth

                w_norm = wb / np.sum(wb)
                d_logits = (probs - target) * w_norm[:, None]

                dW2 = d_logits.T @ h1
                db2 = np.sum(d_logits, axis=0)
                dh1 = d_logits @ W2
                dz1 = dh1 * (z1 > 0.0)
                dW1 = xb.T @ dz1
                db1 = np.sum(dz1, axis=0)

                grads = [dW1, db1, dW2, db2]
                step += 1
                bc1 = 1.0 - beta1 ** step
                bc2 = 1.0 - beta2 ** step
                for pi, (p, g) in enumerate(zip(params, grads)):
                    if pi in (0, 2):
                        p *= 1.0 - lr * weight_decay
                    m_state[pi] = beta1 * m_state[pi] + (1.0 - beta1) * g
                    v_state[pi] = beta2 * v_state[pi] + (1.0 - beta2) * (g * g)
                    m_hat = m_state[pi] / bc1
                    v_hat = v_state[pi] / bc2
                    p -= lr * m_hat / (np.sqrt(v_hat) + eps)

                if l1_w1 > 0.0:
                    thresh = lr * l1_w1
                    W1[:] = np.sign(W1) * np.maximum(np.abs(W1) - thresh, 0.0)

                np.clip(W1, -w1_clip, w1_clip, out=W1)
                np.clip(W2, -w2_clip, w2_clip, out=W2)

            if (epoch + 1) % 8 == 0 or epoch >= epochs - 20:
                dev_h = np.maximum(X_dev_all @ W1 + b1, 0.0)
                dev_logits = dev_h @ W2.T + b2
                dev_preds = np.argmax(dev_logits, axis=1)
                dev_acc = float(np.mean(dev_preds == y_dev_all))
                def_mask = y_dev_all == default_cls
                def_fp = float(np.mean(dev_preds[def_mask] != default_cls)) if np.any(def_mask) else 0.0
                extra_pen = 0.0
                for src_arr, dst_arr, _ in pen_specs:
                    s_mask = np.isin(y_dev_all, src_arr)
                    if np.any(s_mask):
                        extra_pen += 2.5 * float(np.mean(np.isin(dev_preds[s_mask], dst_arr)))
                score = dev_acc - 3.0 * def_fp - extra_pen
                if score > best_score:
                    best_score = score
                    best_weights = tuple(p.copy() for p in params)

    for arr in best_weights:
        assert np.all(np.isfinite(arr)), "Non-finite weight detected"
    return best_weights  # type: ignore


def quantize_model_v3(
    W1_f: np.ndarray,
    b1_f: np.ndarray,
    W2_f: np.ndarray,
    b2_f: np.ndarray,
    calib_feats: List[List[int]],
    calib_labels: List[int],
    input_dim: int,
    lex_dim: int,
    num_classes: int,
    default_cls: int = 0,
    seed: int = 42,
    add_synth_bg: bool = True,
    max_delta_mult: int = 12,
    cushion_units: int = 1,
) -> Tuple[List[int], List[int], List[int], List[int], int]:
    """Symmetric per-tensor INT8 quantization matching `maple_infer_int8`."""
    rng = random.Random(seed ^ 0x5A5A)
    all_feats = list(calib_feats)
    all_labels = list(calib_labels)
    if add_synth_bg:
        synth_none = [sorted(rng.sample(range(lex_dim), rng.randint(10, min(26, lex_dim)))) for _ in range(350)]
        all_feats.extend(synth_none)
        all_labels.extend([default_cls] * len(synth_none))

    max_w1 = float(np.max(np.abs(W1_f)))
    max_w2 = float(np.max(np.abs(W2_f)))
    scale_w1 = max(max_w1 / 127.0, 1e-8)
    scale_w2 = max(max_w2 / 127.0, 1e-8)

    w1_mat = np.clip(np.rint(W1_f / scale_w1), -127, 127).astype(np.int32)
    b1_vec = np.rint(b1_f / scale_w1).astype(np.int32)
    w2_mat = np.clip(np.rint(W2_f / scale_w2), -127, 127).astype(np.int32)

    y_arr = np.array(all_labels, dtype=np.int32)
    def_mask = y_arr == default_cls

    best_candidate = None
    best_rank = (-1.0, -1e9, -1e9)

    for shift1 in (4, 3, 5, 6):
        scale_h = scale_w1 * float(1 << shift1)
        scale_b2 = scale_h * scale_w2
        b2_base = np.rint(b2_f / scale_b2).astype(np.int32)

        # Compute per-sample max h_q so a single extreme outlier does not force shift1 up unnecessarily
        h_raw = np.broadcast_to(b1_vec.astype(np.int64), (len(all_feats), HIDDEN_DIM)).copy()
        w1_i64 = w1_mat.astype(np.int64)
        for i, fl in enumerate(all_feats):
            if fl:
                h_raw[i] += np.sum(w1_i64[fl], axis=0)
        h_q_all = np.minimum(np.maximum(h_raw, 0) >> shift1, 127)
        max_hq_per_sample = np.max(h_q_all, axis=1) if len(all_feats) else np.array([0])
        p99_hq = float(np.percentile(max_hq_per_sample, 99)) if len(all_feats) else 0.0
        sat_rate = float(np.mean(max_hq_per_sample >= 127)) if len(all_feats) else 0.0
        logits_base = (h_q_all @ w2_mat.astype(np.int64).T + b2_base.astype(np.int64)).astype(np.int32)

        unit = max(int(round(0.25 / max(scale_b2, 1e-9))), 1)
        for mult in range(0, max_delta_mult + 1):
            delta0 = mult * unit
            logits_try = logits_base.copy()
            logits_try[:, default_cls] += delta0
            preds = np.argmax(logits_try, axis=1)
            acc = float(np.mean(preds == y_arr))
            fpr = float(np.mean(preds[def_mask] != default_cls)) if np.any(def_mask) else 0.0
            good_dyn = 1.0 if (sat_rate <= 0.005 and 60.0 <= p99_hq <= 122.0) else (0.5 if sat_rate <= 0.01 else 0.0)
            low_fpr = 1.0 if fpr <= 0.003 else 0.0
            rank = (good_dyn + low_fpr, acc - 4.0 * fpr, -abs(p99_hq - 96.0))
            if rank > best_rank:
                best_rank = rank
                b2_q = b2_base.tolist()
                b2_q[default_cls] += delta0 + cushion_units * unit
                best_candidate = (
                    w1_mat.reshape(-1).tolist(),
                    b1_vec.tolist(),
                    w2_mat.reshape(-1).tolist(),
                    b2_q,
                    shift1,
                )

    assert best_candidate is not None
    return best_candidate


# =============================================================================
# Evaluation Helpers
# =============================================================================


def evaluate_int8_generic(
    w1: Sequence[int],
    b1: Sequence[int],
    w2: Sequence[int],
    b2: Sequence[int],
    input_dim: int,
    num_classes: int,
    shift1: int,
    feats_list: Sequence[Sequence[int]],
    labels: Sequence[int],
    class_names: Sequence[str],
    default_cls: int = 0,
) -> Dict[str, object]:
    w1_m = np.array(w1, dtype=np.int32).reshape(input_dim, HIDDEN_DIM)
    b1_v = np.array(b1, dtype=np.int32)
    w2_m = np.array(w2, dtype=np.int32).reshape(num_classes, HIDDEN_DIM)
    b2_v = np.array(b2, dtype=np.int32)

    logits, max_hq = infer_int8_batch_numpy(w1_m, b1_v, w2_m, b2_v, shift1, feats_list)
    part = np.sort(logits, axis=1)
    top1_vals = part[:, -1]
    top2_vals = part[:, -2]
    margins = top1_vals - top2_vals
    preds = np.argmax(logits, axis=1)
    y_arr = np.array(labels, dtype=np.int32)

    tp = Counter()
    fp = Counter()
    fn = Counter()
    conf = Counter()
    for t, p in zip(y_arr.tolist(), preds.tolist()):
        if t == p:
            tp[t] += 1
        else:
            fp[p] += 1
            fn[t] += 1
            conf[(t, p)] += 1

    per_class = []
    present_f1s = []
    for c in range(num_classes):
        n_c = tp[c] + fn[c]
        prec = tp[c] / (tp[c] + fp[c]) if (tp[c] + fp[c]) > 0 else 1.0
        rec = tp[c] / n_c if n_c > 0 else 1.0
        f1 = (2 * prec * rec / (prec + rec)) if (prec + rec) > 0 else 0.0
        if n_c > 0:
            present_f1s.append(f1)
        per_class.append((c, class_names[c], n_c, prec, rec, f1))

    correct_mask = preds == y_arr
    def_mask = y_arr == default_cls
    pos_mask = y_arr != default_cls

    return {
        "n": len(labels),
        "accuracy": float(np.mean(correct_mask)) if len(labels) else 1.0,
        "present_macro_f1": sum(present_f1s) / max(len(present_f1s), 1),
        "default_fpr": float(np.mean(preds[def_mask] != default_cls)) if np.any(def_mask) else 0.0,
        "default_fp": int(np.sum(preds[def_mask] != default_cls)) if np.any(def_mask) else 0,
        "default_total": int(np.sum(def_mask)),
        "max_hq": max_hq,
        "avg_margin_pos": float(np.mean(margins[pos_mask & correct_mask])) if np.any(pos_mask & correct_mask) else 0.0,
        "min_margin_pos": int(np.min(margins[pos_mask & correct_mask])) if np.any(pos_mask & correct_mask) else 0,
        "p10_margin_pos": float(np.percentile(margins[pos_mask & correct_mask], 10)) if np.any(pos_mask & correct_mask) else 0.0,
        "avg_top1_pos": float(np.mean(top1_vals[pos_mask & correct_mask])) if np.any(pos_mask & correct_mask) else 0.0,
        "avg_margin_def": float(np.mean(margins[def_mask & correct_mask])) if np.any(def_mask & correct_mask) else 0.0,
        "per_class": per_class,
        "top_confusions": conf.most_common(12),
        "preds": preds,
        "logits": logits,
        "margins": margins,
    }


# =============================================================================
# End-to-End Pipeline: Model 1 (`api_role_v3.mnet`)
# =============================================================================


def train_and_export_api_v3(
    out_path: Path,
    mined_funcs: Sequence[Dict[str, object]],
    seed: int,
    epochs: int,
) -> Dict[str, object]:
    print("\n" + "=" * 78)
    print("[mnet3:api] Training api_role_v3.mnet (768 -> 32 ReLU -> 28, 25,736 bytes)")
    print("=" * 78)
    rng = random.Random(seed ^ 0xA913)

    # 1. Preserve 100% of existing 24-class isolated-callsite corpus from train_mnet.py
    lex_train_raw, lex_val_raw = mnet2.build_datasets(seed=seed)
    lex_train = [
        ApiV3Example(
            callsite=e,
            has_repo_graph_context=False,
            label=e.label,
            is_hard_negative=e.is_hard_negative,
            sample_weight=(
                2.6 if (e.label == mnet2.CLS_NONE and e.is_hard_negative)
                else (1.9 if e.label == mnet2.CLS_NONE else (1.55 if e.label in mnet2.SAFE_PROTECTIVE_CLASSES else 1.25))
            ),
        )
        for e in lex_train_raw
    ]
    lex_val = [
        ApiV3Example(callsite=e, has_repo_graph_context=False, label=e.label, is_hard_negative=e.is_hard_negative)
        for e in lex_val_raw
    ]

    # 2. Split real-framework mined functions strictly by (repo, callee_name) group (80/20)
    mined_train: List[ApiV3Example] = []
    mined_val: List[ApiV3Example] = []
    if mined_funcs:
        by_cls: Dict[int, Dict[Tuple[str, str], List[ApiV3Example]]] = defaultdict(lambda: defaultdict(list))
        for row in mined_funcs:
            ex = _mined_func_to_api_example(row)
            if ex is None:
                continue
            gkey = (str(row.get("repo", "")), ex.callsite.callee_name.lower())
            by_cls[ex.label][gkey].append(ex)

        cap_per_cls_train = {mnet2.CLS_NONE: 1800}
        cap_per_cls_val = {mnet2.CLS_NONE: 450}
        for cid, groups in sorted(by_cls.items()):
            gkeys = sorted(groups.keys())
            rng.shuffle(gkeys)
            n_val = max(1, int(round(len(gkeys) * 0.20))) if len(gkeys) >= 2 else 0
            val_set = set(gkeys[:n_val])
            c_tr: List[ApiV3Example] = []
            c_va: List[ApiV3Example] = []
            for gk in gkeys:
                if gk in val_set:
                    c_va.extend(groups[gk])
                else:
                    c_tr.extend(groups[gk])
            rng.shuffle(c_tr)
            rng.shuffle(c_va)
            if cid in cap_per_cls_train:
                c_tr = c_tr[: cap_per_cls_train[cid]]
            if cid in cap_per_cls_val:
                c_va = c_va[: cap_per_cls_val[cid]]
            # Add both original real-named AND name-ablated/obfuscated copies of mined training examples!
            for ex in c_tr:
                w = 1.6 if cid >= CLS_ASSERTION_GUARD else (1.5 if cid == mnet2.CLS_NONE else 1.4)
                mined_train.append(ApiV3Example(**{**ex.__dict__, "sample_weight": w}))
                # Name-ablated copy forces reliance on structural buckets 512..591
                if cid != mnet2.CLS_NONE or rng.random() < 0.35:
                    obf = _obfuscate_api_example(ex, rng, "train")
                    mined_train.append(ApiV3Example(**{**obf.__dict__, "sample_weight": w}))
            mined_val.extend(c_va)

    # 3. Synthetic general structural/graph/contract corpora (disjoint train & val)
    struct_train = build_synthetic_structural_api_dataset(seed=seed, split="train", scale=0.78)
    struct_val = build_synthetic_structural_api_dataset(seed=seed, split="val", scale=0.35)
    # Strictly obfuscated structural-only evaluation suite
    obf_val = [e for e in struct_val if e.has_repo_graph_context and e.is_obfuscated]
    # Add extra explicit obfuscated probes for every structurally-distinguishable class
    obf_extra_rng = random.Random(seed ^ 0x0BF0BF)
    for ex in struct_val:
        if ex.has_repo_graph_context and not ex.is_obfuscated and ex.label not in (mnet2.CLS_SINK_PATH, mnet2.CLS_SINK_CODEI):
            obf_val.append(_obfuscate_api_example(ex, obf_extra_rng, "val"))

    train_all = list(lex_train) + list(mined_train) + list(struct_train)
    rng.shuffle(train_all)

    train_feats = [extract_api_v3_features(e) for e in train_all]
    train_labels = [e.label for e in train_all]
    train_weights = [e.sample_weight for e in train_all]

    print(
        f"[mnet3:api] train={len(train_all)} (lex24={len(lex_train)}, mined_real+obf={len(mined_train)}, "
        f"synth_struct={len(struct_train)}) | val_lex24={len(lex_val)}, val_mined={len(mined_val)}, "
        f"val_obf_struct={len(obf_val)}"
    )

    # Confusion-aware focal penalty pairs:
    #  - Protective classes (16..23) must not leak into SINK_* (3..14)
    #  - SINK_* (3..14) with http_caller / ext_source must NEVER leak into FRAMEWORK_SINK_WRAPPER (25)
    #  - Classes 24..27 must not confuse with each other
    sink_list = sorted(mnet2.SINK_CLASSES)
    prot_list = sorted(mnet2.SAFE_PROTECTIVE_CLASSES)
    extra_penalties = [
        (prot_list, sink_list, 7.5),
        (sink_list, [CLS_FRAMEWORK_SINK_WRAPPER], 8.5),
        ([CLS_FRAMEWORK_SINK_WRAPPER], sink_list, 4.5),
        ([CLS_NULLABLE_CONTRACT], [CLS_NONNULL_CONTRACT, mnet2.CLS_NONE], 4.0),
        ([CLS_NONNULL_CONTRACT], [CLS_NULLABLE_CONTRACT, mnet2.CLS_NONE], 4.0),
        ([CLS_ASSERTION_GUARD], [mnet2.CLS_NONE, mnet2.CLS_GUARD_PRED], 4.0),
    ]

    W1, b1, W2, b2 = train_mlp_numpy_generic(
        train_feats=train_feats,
        train_labels=train_labels,
        train_weights=train_weights,
        input_dim=API_INPUT_DIM,
        lex_dim=API_LEX_DIM,
        num_classes=API_NUM_CLASSES,
        default_cls=mnet2.CLS_NONE,
        seed=seed,
        epochs=epochs,
        batch_size=64,
        lr_max=0.012,
        lr_min=0.0003,
        weight_decay=4.5e-3,
        l1_w1=1.2e-4,
        feat_dropout_lex=0.14,
        noise_bits_lex=2,
        w1_clip=0.82,
        w2_clip=1.75,
        focal_default_fp_gain=5.5,
        extra_penalty_pairs=extra_penalties,
        n_random_bg=2600,
        label_smooth=0.008,
    )

    n_calib = max(int(len(train_feats) * 0.12), 500)
    w1_q, b1_q, w2_q, b2_q, shift1 = quantize_model_v3(
        W1, b1, W2, b2,
        calib_feats=train_feats[:n_calib],
        calib_labels=train_labels[:n_calib],
        input_dim=API_INPUT_DIM,
        lex_dim=API_LEX_DIM,
        num_classes=API_NUM_CLASSES,
        default_cls=mnet2.CLS_NONE,
        seed=seed,
        add_synth_bg=True,
        max_delta_mult=8,
        cushion_units=0,
    )

    blob = serialize_mnet3(w1_q, b1_q, w2_q, b2_q, API_INPUT_DIM, API_NUM_CLASSES, shift1)
    assert len(blob) == API_EXPECTED_SIZE == 25_736
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(blob)

    # Round-trip deserialize & bit-exact integer check
    disk_blob = out_path.read_bytes()
    assert len(disk_blob) == API_EXPECTED_SIZE
    dw1, db1, dw2, db2, dshift1 = deserialize_mnet3(disk_blob, API_INPUT_DIM, API_NUM_CLASSES)

    lex_val_feats = [extract_api_v3_features(e) for e in lex_val]
    obf_val_feats = [extract_api_v3_features(e) for e in obf_val]
    verify_bit_exact(dw1, db1, dw2, db2, API_INPUT_DIM, API_NUM_CLASSES, dshift1, lex_val_feats[:64] + obf_val_feats[:64])

    # Evaluate 1: Original 24-class isolated callsite OOD val (bucket 512 == 0)
    m_lex = evaluate_int8_generic(
        dw1, db1, dw2, db2, API_INPUT_DIM, API_NUM_CLASSES, dshift1,
        lex_val_feats, [e.label for e in lex_val], API_CLASS_NAMES, default_cls=mnet2.CLS_NONE,
    )
    lex_leak_24_27 = int(np.sum(m_lex["preds"] >= CLS_ASSERTION_GUARD))
    lex_san_mask = np.isin([e.label for e in lex_val], prot_list)
    lex_san_as_sink = int(np.sum(np.isin(m_lex["preds"][lex_san_mask], sink_list)))

    # Evaluate 2: Held-out Obfuscated-Name Structural Generalization
    m_obf = evaluate_int8_generic(
        dw1, db1, dw2, db2, API_INPUT_DIM, API_NUM_CLASSES, dshift1,
        obf_val_feats, [e.label for e in obf_val], API_CLASS_NAMES, default_cls=mnet2.CLS_NONE,
    )
    # Check hard negative invariant: direct_sink && (ext_source || http_caller) NEVER predicted as FRAMEWORK_SINK_WRAPPER
    hn_sink_idx = [
        i for i, e in enumerate(obf_val)
        if e.body_has_direct_sink and (e.body_has_external_source or e.has_http_caller)
    ]
    hn_sink_mis_as_wrap = sum(1 for i in hn_sink_idx if int(m_obf["preds"][i]) == CLS_FRAMEWORK_SINK_WRAPPER)

    # Evaluate 3: Held-out Real-Framework Mined Graph Val
    m_mined = None
    if mined_val:
        mined_val_feats = [extract_api_v3_features(e) for e in mined_val]
        m_mined = evaluate_int8_generic(
            dw1, db1, dw2, db2, API_INPUT_DIM, API_NUM_CLASSES, dshift1,
            mined_val_feats, [e.label for e in mined_val], API_CLASS_NAMES, default_cls=mnet2.CLS_NONE,
        )

    print(f"[mnet3:api] wrote {out_path} ({len(disk_blob)} bytes, shift1={dshift1}, max_hq={m_lex['max_hq']}/127)")
    print(
        f"[mnet3:api] 24-class Isolated OOD Val : acc={m_lex['accuracy']:.2%} "
        f"(macro_f1={m_lex['present_macro_f1']:.2%}, NONE_FPR={m_lex['default_fpr']:.2%} "
        f"[{m_lex['default_fp']}/{m_lex['default_total']}], san_as_sink={lex_san_as_sink}, "
        f"leak_to_24..27={lex_leak_24_27})"
    )
    print(
        f"[mnet3:api] Obfuscated Structural Val : acc={m_obf['accuracy']:.2%} "
        f"(macro_f1={m_obf['present_macro_f1']:.2%}, NONE_FPR={m_obf['default_fpr']:.2%}, "
        f"ext_or_http_sink_as_wrapper={hn_sink_mis_as_wrap}/{len(hn_sink_idx)}, "
        f"avg_margin_pos={m_obf['avg_margin_pos']:.0f}, p10_margin_pos={m_obf['p10_margin_pos']:.0f}, "
        f"avg_top1_pos={m_obf['avg_top1_pos']:.0f})"
    )
    if m_mined is not None:
        print(
            f"[mnet3:api] Real-Framework Mined Val  : acc={m_mined['accuracy']:.2%} "
            f"(macro_f1={m_mined['present_macro_f1']:.2%}, NONE_FPR={m_mined['default_fpr']:.2%}, "
            f"N={m_mined['n']}, avg_margin_pos={m_mined['avg_margin_pos']:.0f})"
        )

    # Print obfuscated structural per-class breakdown
    print("\n[mnet3:api] Obfuscated-Name Structural Per-Class Metrics:")
    for cid, cname, cnt, prec, rec, f1 in m_obf["per_class"]:  # type: ignore
        if cnt > 0:
            print(f"  {cid:>2}  {cname:<24} N={cnt:>4}  Prec={prec:>7.2%}  Rec={rec:>7.2%}  F1={f1:>7.2%}")

    # Run explicit adversarial obfuscated smoke probes
    probes = [
        ("obf_assert_macro (x99_guard)", ApiV3Example(
            mnet2.CallsiteExample("x99_guard", "", "", 1, "c"),
            has_repo_graph_context=True, in_degree=12, out_degree=1, has_body=True, is_macro_def=True,
            body_has_noreturn_on_param_guard=True, body_has_branch=True, body_lines=2,
            has_internal_caller=True, returns_bool_or_void=True, call_has_null_cmp_arg=True, param_typestate_out_set=True,
        ), CLS_ASSERTION_GUARD),
        ("obf_assert_fn (fn_a1)", ApiV3Example(
            mnet2.CallsiteExample("fn_a1", "", "", 1, "rust"),
            has_repo_graph_context=True, in_degree=4, out_degree=1, has_body=True, is_macro_def=False,
            body_has_noreturn_on_param_guard=True, body_has_branch=True, body_lines=5,
            has_internal_caller=True, returns_bool_or_void=True, call_has_null_cmp_arg=True,
        ), CLS_ASSERTION_GUARD),
        ("obf_sink_wrapper (z_wrap)", ApiV3Example(
            mnet2.CallsiteExample("z_wrap", "q_eng", "", 2, "python"),
            has_repo_graph_context=True, in_degree=6, out_degree=3, has_body=True,
            body_has_direct_sink=True, body_has_external_source=False, has_http_caller=False,
            has_internal_caller=True, is_method_on_class=True, body_lines=14, tainted_arg_ratio=0.0,
        ), CLS_FRAMEWORK_SINK_WRAPPER),
        ("sink_named_internal_wrapper", ApiV3Example(
            mnet2.CallsiteExample("execute_sql", "backend", "DbBackend", 2, "python", has_sql_tpl=True),
            has_repo_graph_context=True, in_degree=8, out_degree=2, has_body=True,
            body_has_direct_sink=True, body_has_external_source=False, has_http_caller=False,
            has_internal_caller=True, is_method_on_class=True, body_lines=18, const_arg_ratio=0.80,
        ), CLS_FRAMEWORK_SINK_WRAPPER),
        ("hard_neg_http_sink (z_wrap+http)", ApiV3Example(
            mnet2.CallsiteExample("z_wrap", "q_eng", "", 2, "python", has_sql_tpl=True),
            has_repo_graph_context=True, in_degree=3, out_degree=2, has_body=True,
            body_has_direct_sink=True, body_has_external_source=False, has_http_caller=True,
            has_internal_caller=True, is_method_on_class=True, body_lines=16, tainted_arg_ratio=0.75,
        ), mnet2.CLS_SINK_SQLI),
        ("hard_neg_extsrc_sink (fn_q9+ext)", ApiV3Example(
            mnet2.CallsiteExample("fn_q9", "", "", 1, "python", has_bash_tpl=True),
            has_repo_graph_context=True, in_degree=1, out_degree=2, has_body=True,
            body_has_direct_sink=True, body_has_external_source=True, has_http_caller=False,
            has_internal_caller=True, body_lines=12, tainted_arg_ratio=0.50,
        ), mnet2.CLS_SINK_CMDI),
        ("obf_nullable (k_get9)", ApiV3Example(
            mnet2.CallsiteExample("k_get9", "", "", 1, "c"),
            has_repo_graph_context=True, in_degree=10, out_degree=2, ret_used_sites=8,
            null_check_ratio=0.875, has_body=True, body_has_branch=True, body_lines=16, has_internal_caller=True,
        ), CLS_NULLABLE_CONTRACT),
        ("obf_nonnull (m_mk7)", ApiV3Example(
            mnet2.CallsiteExample("m_mk7", "", "", 1, "c"),
            has_repo_graph_context=True, in_degree=14, out_degree=2, ret_used_sites=10,
            null_check_ratio=0.0, has_body=True, body_has_branch=True, body_lines=12,
            has_internal_caller=True, body_has_alloc_ret=True,
        ), CLS_NONNULL_CONTRACT),
        ("obf_san_html (m_clean)", ApiV3Example(
            mnet2.CallsiteExample("m_clean", "", "", 1, "typescript"),
            has_repo_graph_context=True, in_degree=5, out_degree=1, ret_used_sites=4,
            null_check_ratio=0.0, has_body=True, body_lines=8, has_internal_caller=True,
            clears_angle_brackets=True, clears_double_quote=True, param_to_ret_sanitized=True,
            body_has_regex_or_replace=True,
        ), mnet2.CLS_SAN_HTML),
        ("obf_san_shell (q_esc)", ApiV3Example(
            mnet2.CallsiteExample("q_esc", "", "", 1, "python"),
            has_repo_graph_context=True, in_degree=4, out_degree=1, has_body=True, body_lines=6,
            has_internal_caller=True, clears_shell_meta=True, param_to_ret_sanitized=True,
        ), mnet2.CLS_SAN_SHELL),
        ("obf_neutral_ambig (v_op4)", ApiV3Example(
            mnet2.CallsiteExample("v_op4", "", "", 2, "go"),
            has_repo_graph_context=True, in_degree=6, out_degree=3, ret_used_sites=5,
            null_check_ratio=0.40, has_body=True, body_has_branch=True, body_lines=20, has_internal_caller=True,
        ), mnet2.CLS_NONE),
    ]
    print("\n[mnet3:api] Obfuscated & Adversarial Probes:")
    probe_ok = 0
    for pname, pex, expected in probes:
        feats = extract_api_v3_features(pex)
        logits, _ = infer_int8_scalar(dw1, db1, dw2, db2, dshift1, API_NUM_CLASSES, feats)
        ranked = sorted(range(API_NUM_CLASSES), key=lambda c: logits[c], reverse=True)
        pred = ranked[0]
        margin = logits[ranked[0]] - logits[ranked[1]]
        ok = pred == expected
        probe_ok += int(ok)
        print(
            f"  [{'PASS' if ok else 'FAIL'}] {pname:<34} exp={API_CLASS_NAMES[expected]:<22} "
            f"pred={API_CLASS_NAMES[pred]:<22} top1={logits[pred]:>6} margin={margin:>6}"
        )
    print(f"[mnet3:api] Probes passed: {probe_ok}/{len(probes)}")

    return {
        "file_size": len(disk_blob),
        "shift1": dshift1,
        "lex24_acc": m_lex["accuracy"],
        "lex24_none_fpr": m_lex["default_fpr"],
        "lex24_san_as_sink": lex_san_as_sink,
        "lex24_leak_24_27": lex_leak_24_27,
        "obf_acc": m_obf["accuracy"],
        "obf_macro_f1": m_obf["present_macro_f1"],
        "obf_hn_sink_as_wrap": hn_sink_mis_as_wrap,
        "obf_hn_sink_total": len(hn_sink_idx),
        "obf_avg_margin_pos": m_obf["avg_margin_pos"],
        "obf_p10_margin_pos": m_obf["p10_margin_pos"],
        "mined_acc": m_mined["accuracy"] if m_mined else None,
        "probes_passed": probe_ok,
        "probes_total": len(probes),
    }


# =============================================================================
# End-to-End Pipeline: Model 2 (`config_secret_v3.mnet`)
# =============================================================================


def train_and_export_config_v3(
    out_path: Path,
    mined_configs: Sequence[Dict[str, object]],
    seed: int,
    epochs: int,
) -> Dict[str, object]:
    print("\n" + "=" * 78)
    print("[mnet3:cfg] Training config_secret_v3.mnet (256 -> 32 ReLU -> 3, 8,452 bytes)")
    print("=" * 78)
    rng = random.Random(seed ^ 0xCF63)

    # 1. Split real-framework mined config records strictly by (repo, key.lower()) group (80/20)
    mined_train: List[ConfigExample] = []
    mined_val: List[ConfigExample] = []
    high_freq_keys_train: List[Tuple[str, int, float, float, float, float]] = []
    high_freq_keys_val: List[Tuple[str, int, float, float, float, float]] = []

    if mined_configs:
        groups: Dict[Tuple[str, str], List[ConfigExample]] = defaultdict(list)
        for row in mined_configs:
            lbl_name = str(row.get("label", ""))
            if lbl_name not in CFG_NAME_TO_CLS:
                continue
            val_s = str(row.get("value", ""))
            if _has_template_or_env_marker(val_s) or (len(val_s) >= 8 and len(set(val_s.lower())) <= 2):
                lbl = CFG_PLACEHOLDER
            else:
                lbl = CFG_BENIGN
            ex = ConfigExample(
                section=str(row.get("section", "")),
                key=str(row.get("key", "")),
                value=val_s,
                repo_key_freq=int(row.get("repo_key_freq", 1)),
                repo_all_upper_ratio=float(row.get("repo_all_upper_ratio", 0.0)),
                repo_mean_entropy=float(row.get("repo_mean_entropy", 0.0)),
                entropy_zscore=float(row.get("entropy_zscore", 0.0)),
                repo_unique_ratio=float(row.get("repo_unique_ratio", 1.0)),
                label=lbl,
                is_enum_schema=(lbl == CFG_BENIGN),
                sample_weight=1.4 if lbl == CFG_BENIGN else 1.8,
            )
            groups[(str(row.get("repo", "")), ex.key.lower())].append(ex)

        gkeys = sorted(groups.keys())
        rng.shuffle(gkeys)
        n_val = max(1, int(round(len(gkeys) * 0.20))) if len(gkeys) >= 2 else 0
        val_set = set(gkeys[:n_val])

        for gk in gkeys:
            items = groups[gk]
            # Cap extremely large single-key groups so training stays balanced while keeping rich variety
            if len(items) > 45:
                rng.shuffle(items)
                items = items[:45]
            sample0 = items[0]
            hf_info = (
                sample0.key,
                sample0.repo_key_freq,
                sample0.repo_all_upper_ratio,
                sample0.repo_mean_entropy,
                0.35,
                sample0.repo_unique_ratio,
            )
            if gk in val_set:
                mined_val.extend(items)
                if sample0.repo_key_freq >= 10 and sample0.repo_all_upper_ratio >= 0.60:
                    high_freq_keys_val.append(hf_info)
            else:
                mined_train.extend(items)
                if sample0.repo_key_freq >= 10 and sample0.repo_all_upper_ratio >= 0.60:
                    high_freq_keys_train.append(hf_info)

        rng.shuffle(mined_train)
        mined_train = mined_train[:3800]
        rng.shuffle(mined_val)
        mined_val = mined_val[:1400]

    # 2. Synthetic general config/secret/placeholder corpora (disjoint train & val)
    synth_train = build_synthetic_config_dataset(
        seed=seed, split="train", scale=1.0, mined_high_freq_keys=high_freq_keys_train
    )
    synth_val = build_synthetic_config_dataset(
        seed=seed, split="val", scale=0.45, mined_high_freq_keys=high_freq_keys_val
    )

    train_all = list(mined_train) + list(synth_train)
    rng.shuffle(train_all)

    train_feats = [extract_config_v3_features(e) for e in train_all]
    train_labels = [e.label for e in train_all]
    train_weights = [e.sample_weight for e in train_all]

    print(
        f"[mnet3:cfg] train={len(train_all)} (mined_real={len(mined_train)}, synth={len(synth_train)}) | "
        f"val_ood={len(synth_val)}, val_mined_real={len(mined_val)}"
    )

    # Heavy focal penalties against ANY BENIGN_SCHEMA or PLACEHOLDER_REF being called HARDCODED_SECRET!
    extra_penalties = [
        ([CFG_BENIGN], [CFG_SECRET], 8.0),
        ([CFG_PLACEHOLDER], [CFG_SECRET], 8.0),
        ([CFG_SECRET], [CFG_BENIGN, CFG_PLACEHOLDER], 5.5),
    ]

    W1, b1, W2, b2 = train_mlp_numpy_generic(
        train_feats=train_feats,
        train_labels=train_labels,
        train_weights=train_weights,
        input_dim=CFG_INPUT_DIM,
        lex_dim=CFG_LEX_DIM,
        num_classes=CFG_NUM_CLASSES,
        default_cls=CFG_BENIGN,
        seed=seed ^ 0xCF6,
        epochs=epochs,
        batch_size=64,
        lr_max=0.011,
        lr_min=0.0003,
        weight_decay=4.0e-3,
        l1_w1=1.0e-4,
        feat_dropout_lex=0.10,
        noise_bits_lex=1,
        w1_clip=0.85,
        w2_clip=1.75,
        focal_default_fp_gain=5.0,
        extra_penalty_pairs=extra_penalties,
        n_random_bg=0,
        label_smooth=0.005,
    )

    n_calib = max(int(len(train_feats) * 0.15), 400)
    w1_q, b1_q, w2_q, b2_q, shift1 = quantize_model_v3(
        W1, b1, W2, b2,
        calib_feats=train_feats[:n_calib],
        calib_labels=train_labels[:n_calib],
        input_dim=CFG_INPUT_DIM,
        lex_dim=CFG_LEX_DIM,
        num_classes=CFG_NUM_CLASSES,
        default_cls=CFG_BENIGN,
        seed=seed ^ 0xCF6,
        add_synth_bg=False,
        max_delta_mult=4,
        cushion_units=0,
    )

    blob = serialize_mnet3(w1_q, b1_q, w2_q, b2_q, CFG_INPUT_DIM, CFG_NUM_CLASSES, shift1)
    assert len(blob) == CFG_EXPECTED_SIZE == 8_452
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(blob)

    disk_blob = out_path.read_bytes()
    assert len(disk_blob) == CFG_EXPECTED_SIZE
    dw1, db1, dw2, db2, dshift1 = deserialize_mnet3(disk_blob, CFG_INPUT_DIM, CFG_NUM_CLASSES)

    val_ood_feats = [extract_config_v3_features(e) for e in synth_val]
    verify_bit_exact(dw1, db1, dw2, db2, CFG_INPUT_DIM, CFG_NUM_CLASSES, dshift1, val_ood_feats[:64])

    m_ood = evaluate_int8_generic(
        dw1, db1, dw2, db2, CFG_INPUT_DIM, CFG_NUM_CLASSES, dshift1,
        val_ood_feats, [e.label for e in synth_val], CFG_CLASS_NAMES, default_cls=CFG_BENIGN,
    )

    # Check exact FP on enum/schema configs and recall on real-shape secrets
    enum_idx = [i for i, e in enumerate(synth_val) if e.is_enum_schema]
    enum_fp_secret = sum(1 for i in enum_idx if int(m_ood["preds"][i]) == CFG_SECRET)
    sec_idx = [i for i, e in enumerate(synth_val) if e.label == CFG_SECRET]
    sec_tp = sum(1 for i in sec_idx if int(m_ood["preds"][i]) == CFG_SECRET)
    sec_recall = sec_tp / max(len(sec_idx), 1)
    obf_idx = [i for i, e in enumerate(synth_val) if e.is_obfuscated_key]
    obf_acc = sum(1 for i in obf_idx if int(m_ood["preds"][i]) == synth_val[i].label) / max(len(obf_idx), 1)

    m_mined = None
    mined_fp_secret = 0
    if mined_val:
        mv_feats = [extract_config_v3_features(e) for e in mined_val]
        m_mined = evaluate_int8_generic(
            dw1, db1, dw2, db2, CFG_INPUT_DIM, CFG_NUM_CLASSES, dshift1,
            mv_feats, [e.label for e in mined_val], CFG_CLASS_NAMES, default_cls=CFG_BENIGN,
        )
        mined_fp_secret = int(np.sum(m_mined["preds"] == CFG_SECRET))

    print(f"[mnet3:cfg] wrote {out_path} ({len(disk_blob)} bytes, shift1={dshift1}, max_hq={m_ood['max_hq']}/127)")
    print(
        f"[mnet3:cfg] OOD Config Val       : acc={m_ood['accuracy']:.2%} "
        f"(macro_f1={m_ood['present_macro_f1']:.2%}, enum_FP_as_secret={enum_fp_secret}/{len(enum_idx)}, "
        f"secret_recall={sec_recall:.2%} [{sec_tp}/{len(sec_idx)}], obf_key_acc={obf_acc:.2%}, "
        f"avg_margin_pos={m_ood['avg_margin_pos']:.0f}, p10_margin_pos={m_ood['p10_margin_pos']:.0f})"
    )
    if m_mined is not None:
        print(
            f"[mnet3:cfg] Real-Framework Val   : acc={m_mined['accuracy']:.2%} "
            f"(N={m_mined['n']}, FP_as_HARDCODED_SECRET={mined_fp_secret}/{m_mined['n']})"
        )

    print("\n[mnet3:cfg] Per-Class OOD Metrics:")
    for cid, cname, cnt, prec, rec, f1 in m_ood["per_class"]:  # type: ignore
        print(f"  {cid:>2}  {cname:<20} N={cnt:>4}  Prec={prec:>7.2%}  Rec={rec:>7.2%}  F1={f1:>7.2%}")

    # Adversarial config smoke probes
    cfg_probes = [
        ("enum_under_bare_token (freq=200)", ConfigExample(
            "commands", "token", "EXACT_MATCH",
            repo_key_freq=200, repo_all_upper_ratio=0.92, repo_mean_entropy=2.4, entropy_zscore=0.4, repo_unique_ratio=0.22,
        ), CFG_BENIGN),
        ("enum_single_word_upper (freq=1)", ConfigExample(
            "schema", "token", "READONLY", repo_key_freq=1,
        ), CFG_BENIGN),
        ("locale_sentence_under_password", ConfigExample(
            "messages", "password", "Enter your account password to continue", repo_key_freq=1,
        ), CFG_BENIGN),
        ("benign_sha256_checksum", ConfigExample(
            "artifact", "sha256", "9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08", repo_key_freq=1,
        ), CFG_BENIGN),
        ("secret_prefix_delim_obf_key", ConfigExample(
            "cfg", "zz_99", "pk_live_8xK2mP7vL4qR9nW3zB6cF1hJ5sT0yD", repo_key_freq=1,
        ), CFG_SECRET),
        ("secret_anomalous_in_enum_key", ConfigExample(
            "commands", "token", "k9XmP2qR7vL4nW8zB3cF6hJ1sT5yD0aE",
            repo_key_freq=180, repo_all_upper_ratio=0.91, repo_mean_entropy=2.1, entropy_zscore=4.8, repo_unique_ratio=0.20,
        ), CFG_SECRET),
        ("secret_hex_compound_key", ConfigExample(
            "auth", "gateway_hmac_secret", "a1b2c3d4e5f60718293a4b5c6d7e8f90", repo_key_freq=1,
        ), CFG_SECRET),
        ("secret_pem_header", ConfigExample(
            "tls", "k_01", "-----BEGIN PRIVATE KEY-----\nMIIEvQIBADANBgkqhkiG9w0BAQEFAASCBKcw\n-----END PRIVATE KEY-----",
            repo_key_freq=1,
        ), CFG_SECRET),
        ("placeholder_env_ref", ConfigExample(
            "auth", "gateway_api_key", "${GATEWAY_API_KEY}", repo_key_freq=1,
        ), CFG_PLACEHOLDER),
        ("placeholder_vault_ref", ConfigExample(
            "db", "portal_password", "vault:secret/data/portal_password", repo_key_freq=1,
        ), CFG_PLACEHOLDER),
        ("placeholder_mask_xxx", ConfigExample(
            "payments", "billing_api_key", "xxxxxxxxxxxxxxxxxxxxxxxx", repo_key_freq=1,
        ), CFG_PLACEHOLDER),
        ("changeme_never_secret", ConfigExample(
            "db", "portal_password", "CHANGEME_IN_PROD", repo_key_freq=1,
        ), CFG_BENIGN),
    ]
    print("\n[mnet3:cfg] Config & Secret Probes:")
    cprobe_ok = 0
    for pname, pex, expected in cfg_probes:
        feats = extract_config_v3_features(pex)
        logits, _ = infer_int8_scalar(dw1, db1, dw2, db2, dshift1, CFG_NUM_CLASSES, feats)
        ranked = sorted(range(CFG_NUM_CLASSES), key=lambda c: logits[c], reverse=True)
        pred = ranked[0]
        margin = logits[ranked[0]] - logits[ranked[1]]
        ok = pred == expected
        cprobe_ok += int(ok)
        print(
            f"  [{'PASS' if ok else 'FAIL'}] {pname:<34} exp={CFG_CLASS_NAMES[expected]:<18} "
            f"pred={CFG_CLASS_NAMES[pred]:<18} top1={logits[pred]:>6} margin={margin:>6}"
        )
    print(f"[mnet3:cfg] Probes passed: {cprobe_ok}/{len(cfg_probes)}")

    return {
        "file_size": len(disk_blob),
        "shift1": dshift1,
        "ood_acc": m_ood["accuracy"],
        "ood_macro_f1": m_ood["present_macro_f1"],
        "enum_fp_secret": enum_fp_secret,
        "enum_total": len(enum_idx),
        "secret_recall": sec_recall,
        "secret_tp": sec_tp,
        "secret_total": len(sec_idx),
        "obf_key_acc": obf_acc,
        "avg_margin_pos": m_ood["avg_margin_pos"],
        "p10_margin_pos": m_ood["p10_margin_pos"],
        "mined_acc": m_mined["accuracy"] if m_mined else None,
        "mined_fp_secret": mined_fp_secret,
        "mined_total": len(mined_val),
        "probes_passed": cprobe_ok,
        "probes_total": len(cfg_probes),
    }


def _load_jsonl(path: Path) -> List[Dict[str, object]]:
    if not path.exists():
        return []
    rows: List[Dict[str, object]] = []
    with path.open("r", encoding="utf-8") as f:
        for ln in f:
            ln = ln.strip()
            if ln:
                rows.append(json.loads(ln))
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Train and export Maple MNET0003 quantized INT8 models (api_role_v3 + config_secret_v3)."
    )
    models_dir = TOOLS_DIR.parent / "crates" / "maple-lower" / "models"
    parser.add_argument("--api-out", type=Path, default=models_dir / "api_role_v3.mnet")
    parser.add_argument("--cfg-out", type=Path, default=models_dir / "config_secret_v3.mnet")
    parser.add_argument("--mined-dir", type=Path, default=None, help="Directory with mined_graph_functions.jsonl and mined_config_kv.jsonl")
    parser.add_argument(
        "--frameworks-dir",
        type=Path,
        default=mfg.DEFAULT_FRAMEWORKS_DIR,
        help="Fallback directory of cloned frameworks to mine on-the-fly if --mined-dir is omitted.",
    )
    parser.add_argument("--seed", type=int, default=0x4D41504C)
    parser.add_argument("--api-epochs", type=int, default=120)
    parser.add_argument("--cfg-epochs", type=int, default=95)
    args = parser.parse_args()

    mined_funcs: List[Dict[str, object]] = []
    mined_configs: List[Dict[str, object]] = []

    if args.mined_dir is not None and args.mined_dir.exists():
        mined_funcs = _load_jsonl(args.mined_dir / "mined_graph_functions.jsonl")
        mined_configs = _load_jsonl(args.mined_dir / "mined_config_kv.jsonl")
        print(f"[mnet3] Loaded pre-mined corpora from {args.mined_dir}: funcs={len(mined_funcs)}, configs={len(mined_configs)}")
    elif args.frameworks_dir is not None and args.frameworks_dir.exists():
        print(f"[mnet3] Mining frameworks on-the-fly from {args.frameworks_dir}...")
        f_objs, c_objs = mfg.mine_all_frameworks(args.frameworks_dir)
        mined_funcs = [r.__dict__ for r in f_objs]
        mined_configs = [r.__dict__ for r in c_objs]
    else:
        print("[mnet3] No cloned frameworks directory found; training cleanly on synthetic structural + lexical corpora.")

    api_res = train_and_export_api_v3(args.api_out, mined_funcs, seed=args.seed, epochs=args.api_epochs)
    cfg_res = train_and_export_config_v3(args.cfg_out, mined_configs, seed=args.seed, epochs=args.cfg_epochs)

    print("\n" + "=" * 78)
    print("[mnet3] FINAL VERIFICATION SUMMARY")
    print("=" * 78)
    print(json.dumps({"api_role_v3": api_res, "config_secret_v3": cfg_res}, indent=2))

    # Hard quality gates
    assert api_res["lex24_acc"] >= 0.98, f"24-class isolated accuracy too low: {api_res['lex24_acc']:.2%}"
    assert api_res["lex24_leak_24_27"] == 0, f"Isolated callsite leaked into 24..27: {api_res['lex24_leak_24_27']}"
    assert api_res["obf_acc"] >= 0.96, f"Obfuscated structural accuracy too low: {api_res['obf_acc']:.2%}"
    assert api_res["obf_hn_sink_as_wrap"] == 0, f"HTTP/ext-src sink misclassified as wrapper: {api_res['obf_hn_sink_as_wrap']}"
    assert cfg_res["ood_acc"] >= 0.96, f"Config OOD accuracy too low: {cfg_res['ood_acc']:.2%}"
    assert cfg_res["enum_fp_secret"] == 0, f"Enum/schema FP as secret: {cfg_res['enum_fp_secret']}"
    assert cfg_res["secret_recall"] >= 0.98, f"Secret recall too low: {cfg_res['secret_recall']:.2%}"
    assert cfg_res["obf_key_acc"] >= 0.96, f"Obfuscated key accuracy too low: {cfg_res['obf_key_acc']:.2%}"
    print("[mnet3] ALL QUALITY GATES PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
