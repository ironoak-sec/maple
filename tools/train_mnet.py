#!/usr/bin/env python3
"""
Maple MNET0001 INT8 Micro-Classifier Trainer.

Generates a deterministic, general-purpose polyglot API role dataset (standard
library conventions across 13 languages + compositional naming patterns +
coherent adversarial hard negatives + broad neutral business domain APIs),
trains a sparse-feature 512 -> 32 (ReLU) -> 16 MLP with Elastic-Net (L1+L2)
regularization, feature dropout, hash-collision noise augmentation, and
quantization-aware weight bounding, quantizes to exact MNET0001 INT8 format
(17,112 bytes), and verifies bit-exact integer inference matching Maple's
AArch64 NEON / x86_64 SSE2 `maple_infer_int8` assembly kernel.

Uses NumPy when available, with a pure-Python fallback so the script remains
100% zero-third-party-dependency compatible.
"""

from __future__ import annotations

import argparse
import math
import random
import struct
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

try:
    import numpy as np  # type: ignore

    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore
    HAS_NUMPY = False


# =============================================================================
# Exact MNET0001 ABI Constants & Class IDs (matching maple-abi)
# =============================================================================

MNET_MAGIC = b"MNET0001"
INPUT_DIM = 512
HIDDEN_DIM = 32
NUM_CLASSES = 16
EXPECTED_FILE_SIZE = (
    24
    + (INPUT_DIM * HIDDEN_DIM)
    + (HIDDEN_DIM * 4)
    + (NUM_CLASSES * HIDDEN_DIM)
    + (NUM_CLASSES * 4)
)
assert EXPECTED_FILE_SIZE == 17_112

CLASS_NAMES = [
    "NONE",              # 0: safe / neutral / sanitizer / unrelated API (default)
    "SOURCE_HTTP",       # 1: HTTP request params/headers/body/cookies/form/query
    "SOURCE_ENV_FILE",   # 2: untrusted env/CLI/stdin/socket/external read
    "SINK_SQLI",         # 3: raw SQL execution / dynamic query sink
    "SINK_CMDI",         # 4: OS command / shell execution sink
    "SINK_XSS",          # 5: raw HTML response / DOM / template write sink
    "SINK_PATH",         # 6: filesystem open/read/write/delete/send_file sink
    "SINK_SSRF",         # 7: outbound HTTP client fetch / request sink
    "SINK_DESER",        # 8: unsafe native deserialization sink
    "SINK_XXE",          # 9: XML parser sink
    "SINK_LDAPI",        # 10: LDAP search/filter/bind sink
    "SINK_XPATHI",       # 11: XPath evaluate/select sink
    "SINK_CODEI",        # 12: dynamic code eval / script engine / import_module
    "SINK_REDIRECT",     # 13: HTTP redirect sink
    "SINK_HEADER_LOG",   # 14: HTTP response header / CRLF sink
    "PROPAGATOR",        # 15: taint-preserving pure transform
]

CLS_NONE = 0
CLS_SOURCE_HTTP = 1
CLS_SOURCE_ENV_FILE = 2
CLS_SINK_SQLI = 3
CLS_SINK_CMDI = 4
CLS_SINK_XSS = 5
CLS_SINK_PATH = 6
CLS_SINK_SSRF = 7
CLS_SINK_DESER = 8
CLS_SINK_XXE = 9
CLS_SINK_LDAPI = 10
CLS_SINK_XPATHI = 11
CLS_SINK_CODEI = 12
CLS_SINK_REDIRECT = 13
CLS_SINK_HEADER_LOG = 14
CLS_PROPAGATOR = 15

WEB_LANGS = [
    "python", "java", "javascript", "typescript", "go", "rust",
    "php", "ruby", "csharp", "kotlin", "swift",
]
SYS_LANGS = WEB_LANGS + ["c", "cpp"]


# =============================================================================
# Exact Deterministic Feature Hashing (bit-exact with maple-lower/src/mnet.rs)
# =============================================================================

def fnv1a_32(data: bytes) -> int:
    h = 0x811C9DC5
    for b in data:
        h = ((h ^ b) * 0x01000193) & 0xFFFFFFFF
    return h


def feat_bucket(tag: str, val: str) -> int:
    return fnv1a_32(f"{tag}:{val}".encode("utf-8")) % INPUT_DIM


def split_ident(s: str) -> List[str]:
    """
    Splits an identifier/expression on '_', '.', ':', '-', '/', whitespace
    (and other non-alphanumeric separators) AND camelCase / acronym transitions:
      'getUserById' -> ['get', 'user', 'by', 'id']
      'HTTPServer'  -> ['http', 'server']
    Lowercases all tokens and keeps tokens of length >= 2.
    """
    tokens: List[str] = []
    n = len(s)
    start = -1

    def flush(end: int) -> None:
        nonlocal start
        if start >= 0:
            if end - start >= 2:
                tokens.append(s[start:end].lower())
            start = -1

    for i, ch in enumerate(s):
        is_sep = ch in "_.:-/" or ch.isspace() or not (ch.isascii() and ch.isalnum())
        if is_sep:
            flush(i)
            continue
        if start < 0:
            start = i
            continue
        prev = s[i - 1]
        if ch.isupper():
            if prev.islower() or prev.isdigit():
                flush(i)
                start = i
            elif prev.isupper() and (i + 1 < n and s[i + 1].islower()):
                flush(i)
                start = i
    flush(n)
    return tokens


@dataclass(frozen=True)
class CallsiteExample:
    callee_name: str
    receiver_raw: str
    receiver_type: str
    arg_count: int
    lang: str
    has_sql_tpl: bool = False
    has_html_tpl: bool = False
    has_bash_tpl: bool = False
    has_url_arg: bool = False
    is_in_condition: bool = False
    has_out_ref: bool = False
    label: int = CLS_NONE
    is_hard_negative: bool = False
    is_random_neutral: bool = False


def extract_features(ex: CallsiteExample) -> List[int]:
    buckets = set()

    for tok in split_ident(ex.callee_name):
        buckets.add(feat_bucket("ct", tok))

    callee_lower = ex.callee_name.lower()
    if callee_lower:
        buckets.add(feat_bucket("cm", callee_lower))
        alnum = "".join(c for c in callee_lower if c.isascii() and c.isalnum())
        for i in range(len(alnum) - 2):
            buckets.add(feat_bucket("c3", alnum[i : i + 3]))

    for tok in split_ident(ex.receiver_raw):
        buckets.add(feat_bucket("rt", tok))
    for tok in split_ident(ex.receiver_type):
        buckets.add(feat_bucket("rt", tok))

    buckets.add(feat_bucket("ac", str(min(max(ex.arg_count, 0), 4))))
    if ex.lang:
        buckets.add(feat_bucket("lg", ex.lang))
    if ex.has_sql_tpl:
        buckets.add(feat_bucket("st", "sql"))
    if ex.has_html_tpl:
        buckets.add(feat_bucket("st", "html"))
    if ex.has_bash_tpl:
        buckets.add(feat_bucket("st", "bash"))
    if ex.has_url_arg:
        buckets.add(feat_bucket("st", "url"))
    if ex.is_in_condition:
        buckets.add(feat_bucket("st", "cond"))
    if ex.has_out_ref:
        buckets.add(feat_bucket("st", "outref"))

    return sorted(buckets)


# =============================================================================
# Exact Integer Inference (bit-exact with maple_infer_int8 in aarch64.S/x86_64.S)
# =============================================================================

def infer_int8_scalar(
    w1: Sequence[int],
    b1: Sequence[int],
    w2: Sequence[int],
    b2: Sequence[int],
    shift1: int,
    features: Sequence[int],
) -> Tuple[List[int], int]:
    """
    Bit-exact mirror of `maple_infer_int8`:
      1. h[j] = b1[j] + sum_{f in features} w1[f * 32 + j]  (int32)
      2. h_q[j] = min(max(h[j], 0) >> shift1, 127)          (int8 in [0, 127])
      3. out[c] = b2[c] + sum_{j=0..31} h_q[j] * w2[c * 32 + j]  (int32)
    Returns (logits[16], max_hq).
    """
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

    logits = [0] * NUM_CLASSES
    for c in range(NUM_CLASSES):
        acc = b2[c]
        base = c * HIDDEN_DIM
        for j in range(HIDDEN_DIM):
            acc += h_q[j] * w2[base + j]
        logits[c] = acc
    return logits, max_hq


def serialize_mnet(
    w1: Sequence[int],
    b1: Sequence[int],
    w2: Sequence[int],
    b2: Sequence[int],
    shift1: int,
) -> bytes:
    assert len(w1) == INPUT_DIM * HIDDEN_DIM
    assert len(b1) == HIDDEN_DIM
    assert len(w2) == NUM_CLASSES * HIDDEN_DIM
    assert len(b2) == NUM_CLASSES
    assert 0 <= shift1 <= 31

    header = MNET_MAGIC + struct.pack("<4I", INPUT_DIM, HIDDEN_DIM, NUM_CLASSES, shift1)
    w1_bytes = struct.pack(f"<{len(w1)}b", *w1)
    b1_bytes = struct.pack(f"<{len(b1)}i", *b1)
    w2_bytes = struct.pack(f"<{len(w2)}b", *w2)
    b2_bytes = struct.pack(f"<{len(b2)}i", *b2)
    blob = header + w1_bytes + b1_bytes + w2_bytes + b2_bytes
    assert len(blob) == EXPECTED_FILE_SIZE, f"Expected {EXPECTED_FILE_SIZE}, got {len(blob)}"
    return blob


def deserialize_mnet(blob: bytes) -> Tuple[List[int], List[int], List[int], List[int], int]:
    assert len(blob) == EXPECTED_FILE_SIZE, f"Invalid mnet size: {len(blob)}"
    assert blob[:8] == MNET_MAGIC, f"Invalid magic: {blob[:8]!r}"
    in_dim, hid_dim, n_cls, shift1 = struct.unpack_from("<4I", blob, 8)
    assert (in_dim, hid_dim, n_cls) == (INPUT_DIM, HIDDEN_DIM, NUM_CLASSES)
    w1 = list(struct.unpack_from(f"<{INPUT_DIM * HIDDEN_DIM}b", blob, 24))
    b1 = list(struct.unpack_from(f"<{HIDDEN_DIM}i", blob, 16408))
    w2 = list(struct.unpack_from(f"<{NUM_CLASSES * HIDDEN_DIM}b", blob, 16536))
    b2 = list(struct.unpack_from(f"<{NUM_CLASSES}i", blob, 17048))
    return w1, b1, w2, b2, shift1


# =============================================================================
# Compositional Identifier & Dataset Generators
# =============================================================================

def _to_camel(snake: str) -> str:
    parts = [p for p in snake.split("_") if p]
    if not parts:
        return snake
    return parts[0] + "".join(p.capitalize() for p in parts[1:])


def _to_pascal(snake: str) -> str:
    return "".join(p.capitalize() for p in snake.split("_") if p)


def _style_for_lang(snake: str, lang: str, rng: random.Random) -> str:
    if "_" not in snake:
        return snake
    if lang in ("java", "javascript", "typescript", "kotlin", "swift"):
        return _to_camel(snake) if rng.random() < 0.85 else snake
    if lang in ("go", "csharp"):
        r = rng.random()
        if r < 0.60:
            return _to_pascal(snake)
        if r < 0.85:
            return _to_camel(snake)
        return snake
    if lang in ("python", "rust", "ruby", "c"):
        return snake if rng.random() < 0.90 else _to_camel(snake)
    if lang in ("php", "cpp"):
        return snake if rng.random() < 0.60 else _to_camel(snake)
    return snake


def _maybe_type(rec_type: str, lang: str, rng: random.Random) -> str:
    if not rec_type:
        return ""
    if lang in ("java", "go", "rust", "csharp", "cpp", "kotlin", "swift", "typescript"):
        return rec_type if rng.random() < 0.65 else ""
    return rec_type if rng.random() < 0.22 else ""


def _compose_names(
    verbs: Sequence[str],
    mods: Sequence[str],
    nouns: Sequence[str],
    max_items: int,
    rng: random.Random,
) -> List[str]:
    names = []
    for v in verbs:
        for m in mods:
            for n in nouns:
                parts = [p for p in (v, m, n) if p]
                if parts:
                    names.append("_".join(parts))
    rng.shuffle(names)
    return names[:max_items]


def _compose_receivers(
    prefixes: Sequence[str],
    stems: Sequence[Tuple[str, str]],
    rng: random.Random,
    max_items: int = 90,
) -> List[Tuple[str, str]]:
    out = list(stems)
    for pre in prefixes:
        for raw, rtype in stems:
            if raw and pre not in raw:
                out.append((f"{pre}_{raw}", f"{_to_pascal(pre)}{rtype}" if rtype else ""))
    rng.shuffle(out)
    return out[:max_items]


def _sample_examples(
    rng: random.Random,
    label: int,
    count: int,
    receivers: Sequence[Tuple[str, str]],
    callees: Sequence[str],
    langs: Sequence[str],
    arg_counts: Sequence[int],
    p_sql: float = 0.0,
    p_html: float = 0.0,
    p_bash: float = 0.0,
    p_url: float = 0.0,
    p_cond: float = 0.02,
    p_outref: float = 0.02,
    p_empty_recv: float = 0.06,
    is_hard_negative: bool = False,
    is_random_neutral: bool = False,
) -> List[CallsiteExample]:
    out: List[CallsiteExample] = []
    for _ in range(count):
        lang = rng.choice(langs)
        raw_callee = rng.choice(callees)
        callee = _style_for_lang(raw_callee, lang, rng)
        if not receivers or rng.random() < p_empty_recv:
            rec_raw, rec_type = "", ""
        else:
            rec_raw, rt = rng.choice(receivers)
            rec_type = _maybe_type(rt, lang, rng)
        ac = rng.choice(arg_counts)
        out.append(
            CallsiteExample(
                callee_name=callee,
                receiver_raw=rec_raw,
                receiver_type=rec_type,
                arg_count=ac,
                lang=lang,
                has_sql_tpl=rng.random() < p_sql,
                has_html_tpl=rng.random() < p_html,
                has_bash_tpl=rng.random() < p_bash,
                has_url_arg=rng.random() < p_url,
                is_in_condition=rng.random() < p_cond,
                has_out_ref=rng.random() < p_outref,
                label=label,
                is_hard_negative=is_hard_negative,
                is_random_neutral=is_random_neutral,
            )
        )
    return out


def build_datasets(seed: int = 0x4D41504C) -> Tuple[List[CallsiteExample], List[CallsiteExample]]:
    """
    Builds:
      - train_set: ~12,500+ diverse examples across all 16 classes (~39% Class 0 NONE,
        combining curated stdlib APIs, compositional templates, coherent hard
        negatives, and broad neutral business-domain APIs).
      - ood_val_set: ~2,000+ strictly disjoint out-of-distribution examples
        using held-out wrapper prefixes, unseen compositional API names, unseen
        coherent hard negatives, and completely unseen random business-domain words.
    """
    rng = random.Random(seed)
    train: List[CallsiteExample] = []
    val: List[CallsiteExample] = []

    train_prefixes = [
        "app", "svc", "main", "core", "user", "web", "internal", "primary",
        "default", "custom", "api", "srv", "mod", "ctx", "node", "cluster",
    ]
    val_prefixes = ["tenant", "edge", "portal", "gateway", "federated", "region", "canary", "shard"]

    # -------------------------------------------------------------------------
    # Class 1: SOURCE_HTTP
    # -------------------------------------------------------------------------
    http_stems = [
        ("req", "HttpRequest"), ("request", "HttpServletRequest"), ("http_req", "HttpRequest"),
        ("http_request", "WebRequest"), ("ctx", "HttpContext"), ("web_ctx", "WebContext"),
        ("servlet_req", "HttpServletRequest"), ("gin_ctx", "Context"), ("echo_ctx", "Context"),
        ("params", "QueryParams"), ("query_params", "UrlValues"), ("form", "FormData"),
        ("req_headers", "HttpHeaders"), ("req_cookies", "CookieJar"), ("request_body", "RequestBody"),
        ("incoming", "IncomingMessage"), ("req_query", "QueryMap"),
    ]
    http_callees_std = [
        "get_param", "get_parameter", "get_parameter_values", "get_parameter_map",
        "get_query", "get_query_param", "query_param", "get_header", "get_headers",
        "get_cookie", "get_cookies", "get_cookie_value", "get_body", "read_body",
        "get_form", "form_value", "post_form_value", "get_query_string", "get_request_uri",
        "get_path_info", "get_remote_host", "get_input_stream", "get_reader",
        "path_param", "route_param", "param", "query", "cookie", "header",
        "get_raw_body", "multipart_field", "multipart_param", "get_original_filename",
        "get_submitted_filename",
    ]
    http_callees_comp = _compose_names(
        ["get", "read", "extract", "fetch", "parse", "take"],
        ["", "http", "req", "request", "raw", "url", "multipart"],
        ["param", "query", "query_param", "header", "cookie", "body", "form", "form_field", "route_param", "path_param", "body_text"],
        180, rng,
    )
    train += _sample_examples(
        rng, CLS_SOURCE_HTTP, 240, _compose_receivers(train_prefixes, http_stems, rng),
        http_callees_std, WEB_LANGS, [0, 1, 2], p_cond=0.05, p_empty_recv=0.04,
    )
    train += _sample_examples(
        rng, CLS_SOURCE_HTTP, 260, _compose_receivers(train_prefixes, http_stems, rng),
        http_callees_comp, WEB_LANGS, [0, 1, 2], p_cond=0.04, p_empty_recv=0.14,
    )

    val += _sample_examples(
        rng, CLS_SOURCE_HTTP, 95,
        _compose_receivers(val_prefixes, [("req", "HttpRequest"), ("http_req", "ApiRequest"), ("web_ctx", "RequestContext"), ("req_ctx", "HttpContext")], rng, 40),
        [
            "read_query_param", "extract_http_param", "fetch_header_value", "get_request_header",
            "read_cookie_param", "extract_form_value", "get_body_text", "read_route_param",
            "get_http_cookie", "read_http_param", "query_param_value", "get_multipart_param",
            "extract_req_cookie", "read_request_query", "fetch_request_body", "get_form_param",
        ],
        WEB_LANGS, [0, 1, 2], p_cond=0.05, p_empty_recv=0.05,
    )

    # -------------------------------------------------------------------------
    # Class 2: SOURCE_ENV_FILE
    # -------------------------------------------------------------------------
    env_stems = [
        ("os", "OsModule"), ("env", "Environment"), ("environ", "EnvMap"),
        ("process", "Process"), ("sys", "SysModule"), ("system", "System"),
        ("stdin", "Stdin"), ("bufio", "BufReader"), ("console", "ConsoleReader"),
        ("scanner", "Scanner"), ("socket", "TcpSocket"), ("sock", "Socket"),
        ("tcp_stream", "TcpStream"), ("udp_socket", "UdpSocket"), ("net_conn", "NetConn"),
        ("ipc", "IpcChannel"), ("cli", "CliArgs"), ("argv", "Argv"),
    ]
    env_callees_std = [
        "getenv", "get_env", "lookup_env", "var_os", "environ_get", "get_property",
        "read_line", "readline", "readlines", "next_line", "read_stdin", "raw_input",
        "gets", "fgets", "scanf", "recv", "recvfrom", "recv_from", "socket_recv",
        "read_datagram", "read_packet", "read_frame", "read_argv", "read_cli",
    ]
    env_callees_comp = _compose_names(
        ["get", "read", "lookup", "fetch", "recv", "load"],
        ["", "env", "environment", "stdin", "cli", "argv", "socket", "ipc", "console", "system", "external"],
        ["env", "env_var", "var", "value", "stdin", "line", "cli_arg", "arg", "packet", "frame", "socket", "input", "bytes", "string"],
        190, rng,
    )
    train += _sample_examples(
        rng, CLS_SOURCE_ENV_FILE, 240, _compose_receivers(train_prefixes, env_stems, rng),
        env_callees_std, SYS_LANGS, [0, 1, 2], p_outref=0.08, p_empty_recv=0.08,
    )
    train += _sample_examples(
        rng, CLS_SOURCE_ENV_FILE, 260, _compose_receivers(train_prefixes, env_stems, rng),
        env_callees_comp, SYS_LANGS, [0, 1, 2], p_outref=0.06, p_empty_recv=0.14,
    )

    val += _sample_examples(
        rng, CLS_SOURCE_ENV_FILE, 95,
        _compose_receivers(val_prefixes, [("env", "HostEnvironment"), ("stdin", "StdinReader"), ("sock", "SocketStream"), ("cli", "CliReader"), ("ipc", "UnixSocket")], rng, 40),
        [
            "read_environment_var", "get_env_value", "read_stdin_line", "recv_packet",
            "read_socket_bytes", "get_argv_param", "read_cli_value", "lookup_env_var",
            "read_console_input", "socket_read_frame", "fetch_cli_arg", "read_env_string",
            "recv_socket_frame", "read_ipc_packet", "get_system_env", "read_external_line",
        ],
        SYS_LANGS, [0, 1, 2], p_outref=0.06, p_empty_recv=0.06,
    )

    # -------------------------------------------------------------------------
    # Class 3: SINK_SQLI
    # -------------------------------------------------------------------------
    sql_stems = [
        ("db", "Database"), ("database", "Database"), ("conn", "DbConnection"),
        ("connection", "SqlConnection"), ("cursor", "DbCursor"), ("cur", "Cursor"),
        ("stmt", "Statement"), ("statement", "Statement"), ("sql", "SqlClient"),
        ("pool", "ConnectionPool"), ("tx", "Transaction"), ("session", "DbSession"),
        ("entity_manager", "EntityManager"), ("jdbc", "JdbcTemplate"), ("knex", "Knex"),
        ("sequelize", "Sequelize"), ("prisma", "PrismaClient"), ("gorm", "GormDb"),
        ("sqlx", "SqlxPool"), ("pdo", "PDO"), ("mysqli", "MySQLi"), ("pg", "PgClient"),
        ("sqlite", "SqliteConn"), ("query_runner", "QueryRunner"),
    ]
    sql_callees_std = [
        "execute", "exec", "execute_query", "execute_update", "execute_sql",
        "exec_sql", "exec_raw", "raw_query", "query", "query_raw", "query_row",
        "query_context", "exec_context", "create_native_query", "create_query",
        "create_sql_query", "raw", "unsafe_raw", "execute_raw_unsafe", "query_raw_unsafe",
        "mysql_query", "mysqli_query", "pg_query", "sqlite_exec", "sqlite3_exec",
        "select_raw", "where_raw", "order_raw", "having_raw", "executescript", "executemany",
    ]
    sql_callees_comp = _compose_names(
        ["exec", "execute", "run", "query", "eval", "invoke", "issue", "perform"],
        ["", "raw", "dynamic", "native", "direct", "unsafe", "unprepared", "inline", "adhoc"],
        ["sql", "query", "sql_query", "statement", "stmt", "sql_statement", "sql_string", "select"],
        180, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_SQLI, 250, _compose_receivers(train_prefixes, sql_stems, rng),
        sql_callees_std, WEB_LANGS, [1, 2, 3], p_sql=0.48, p_empty_recv=0.05,
    )
    train += _sample_examples(
        rng, CLS_SINK_SQLI, 260, _compose_receivers(train_prefixes, sql_stems, rng),
        sql_callees_comp, WEB_LANGS, [1, 2, 3], p_sql=0.45, p_empty_recv=0.10,
    )

    val += _sample_examples(
        rng, CLS_SINK_SQLI, 100,
        _compose_receivers(val_prefixes, [("db", "SqlDatabase"), ("conn", "DatabaseConn"), ("pool", "PostgresPool"), ("cursor", "SqlCursor"), ("tx", "SqlTransaction")], rng, 40),
        [
            "run_raw_statement", "exec_dynamic_sql", "execute_sql_string", "query_raw_sql",
            "run_native_sql", "exec_sql_query", "execute_raw_query", "eval_sql_query",
            "raw_sql_select", "exec_unprepared_sql", "query_sql_raw", "execute_dynamic_query",
            "issue_raw_sql", "run_adhoc_sql", "exec_inline_query", "query_native_sql",
        ],
        WEB_LANGS, [1, 2, 3], p_sql=0.45, p_empty_recv=0.05,
    )

    # -------------------------------------------------------------------------
    # Class 4: SINK_CMDI
    # -------------------------------------------------------------------------
    cmd_stems = [
        ("os", "OsModule"), ("subprocess", "Subprocess"), ("proc", "Process"),
        ("process", "Process"), ("child_process", "ChildProcess"), ("runtime", "Runtime"),
        ("shell", "Shell"), ("sh", "Shell"), ("bash", "BashShell"), ("cmd", "Command"),
        ("command", "Command"), ("exec", "ExecModule"), ("process_builder", "ProcessBuilder"),
        ("pty", "Pty"), ("ssh", "SshClient"), ("popen", "Popen"),
    ]
    cmd_callees_std = [
        "system", "popen", "popen2", "popen3", "exec", "exec_sync", "exec_file",
        "spawn", "spawn_sync", "shell_exec", "passthru", "proc_open", "check_output",
        "check_call", "getoutput", "getstatusoutput", "start_process", "fork_exec",
        "execl", "execv", "execve", "execvp", "win_exec", "shell_execute", "create_process",
        "system_exec",
    ]
    cmd_callees_comp = _compose_names(
        ["exec", "execute", "run", "spawn", "invoke", "launch", "start", "capture"],
        ["", "os", "shell", "bash", "sys", "system", "sub", "cmd"],
        ["cmd", "command", "shell", "bash", "process", "subprocess", "shell_cmd", "cmd_line", "bash_cmd"],
        180, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_CMDI, 240, _compose_receivers(train_prefixes, cmd_stems, rng),
        cmd_callees_std, SYS_LANGS, [1, 2, 3], p_bash=0.48, p_empty_recv=0.08,
    )
    train += _sample_examples(
        rng, CLS_SINK_CMDI, 260, _compose_receivers(train_prefixes, cmd_stems, rng),
        cmd_callees_comp, SYS_LANGS, [1, 2, 3], p_bash=0.45, p_empty_recv=0.12,
    )

    val += _sample_examples(
        rng, CLS_SINK_CMDI, 95,
        _compose_receivers(val_prefixes, [("shell", "ShellRunner"), ("proc", "OsProcess"), ("cmd", "CommandRunner"), ("sh", "SubprocessRunner"), ("ssh", "SshShell")], rng, 40),
        [
            "invoke_os_command", "spawn_shell_cmd", "run_shell_command", "exec_os_cmd",
            "execute_bash_cmd", "launch_shell_process", "run_system_cmd", "exec_subprocess",
            "spawn_bash_command", "invoke_shell_cmd", "run_cmd_line", "system_exec",
            "launch_os_process", "capture_shell_cmd", "start_shell_cmd", "exec_shell_line",
        ],
        SYS_LANGS, [1, 2, 3], p_bash=0.45, p_empty_recv=0.06,
    )

    # -------------------------------------------------------------------------
    # Class 5: SINK_XSS
    # -------------------------------------------------------------------------
    xss_stems = [
        ("res", "HttpResponse"), ("resp", "HttpResponse"), ("response", "HttpServletResponse"),
        ("http_resp", "HttpResponse"), ("http_response", "ResponseWriter"),
        ("writer", "HtmlWriter"), ("out", "PrintWriter"), ("print_writer", "PrintWriter"),
        ("response_writer", "ResponseWriter"), ("html_writer", "HtmlWriter"),
        ("dom", "Document"), ("doc", "Document"), ("document", "Document"),
        ("el", "HTMLElement"), ("element", "Element"), ("node", "DomNode"),
        ("tmpl", "Template"), ("template", "TemplateEngine"), ("jinja", "JinjaEnv"),
        ("ejs", "EjsEngine"), ("view", "HtmlView"), ("page", "HtmlPage"),
        ("markup", "Markup"), ("jquery", "JQuery"),
    ]
    xss_callees_std = [
        "inner_html", "outer_html", "insert_adjacent_html", "document_write",
        "set_inner_html", "dangerously_set_inner_html", "render_template_string",
        "mark_safe", "trust_as_html", "bypass_security_trust_html", "compile_template_string",
        "write", "writeln", "println", "send", "render", "html", "echo_html",
    ]
    xss_callees_comp = _compose_names(
        ["write", "send", "render", "emit", "output", "print", "inject", "append", "set", "respond"],
        ["", "raw", "unsafe", "dom", "inner", "response"],
        ["html", "markup", "markup_body", "html_body", "html_string", "template", "template_string", "html_response"],
        180, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_XSS, 240, _compose_receivers(train_prefixes, xss_stems, rng),
        xss_callees_std, WEB_LANGS, [1, 2], p_html=0.52, p_empty_recv=0.05,
    )
    train += _sample_examples(
        rng, CLS_SINK_XSS, 260, _compose_receivers(train_prefixes, xss_stems, rng),
        xss_callees_comp, WEB_LANGS, [1, 2], p_html=0.48, p_empty_recv=0.10,
    )

    val += _sample_examples(
        rng, CLS_SINK_XSS, 95,
        _compose_receivers(val_prefixes, [("writer", "HtmlResponseWriter"), ("dom", "DomDocument"), ("el", "DomElement"), ("resp", "HttpResponse"), ("tmpl", "HtmlTemplate"), ("view", "MarkupRenderer")], rng, 40),
        [
            "emit_raw_markup", "render_raw_html", "write_html_body", "inject_inner_html",
            "send_html_response", "output_raw_html", "set_raw_html", "render_unsafe_template",
            "write_dom_html", "append_raw_html", "respond_raw_html", "render_html_string",
            "emit_html_body", "print_raw_markup", "write_raw_template", "send_markup_body",
        ],
        WEB_LANGS, [1, 2], p_html=0.48, p_empty_recv=0.05,
    )

    # -------------------------------------------------------------------------
    # Class 6: SINK_PATH
    # -------------------------------------------------------------------------
    path_stems = [
        ("fs", "FileSystem"), ("os", "OsModule"), ("io", "IoModule"), ("file", "File"),
        ("files", "Files"), ("path", "Path"), ("pathlib", "Path"), ("shutil", "Shutil"),
        ("ioutil", "IoUtil"), ("filepath", "Filepath"), ("storage", "FileStorage"),
        ("disk", "DiskFs"), ("file_sys", "FileSystem"), ("dir", "Directory"),
        ("zip", "ZipFile"), ("tar", "TarFile"), ("archive", "Archive"),
    ]
    path_callees_std = [
        "open", "open_file", "read_file", "read_file_sync", "read_to_string",
        "read_bytes", "read_all_bytes", "read_all_lines", "write_file", "write_file_sync",
        "write_bytes", "append_file", "create_file", "delete_file", "remove_file",
        "unlink", "unlink_sync", "rmdir", "rm_rf", "rmtree", "rename_file",
        "copy_file", "move_file", "mkdir", "makedirs", "send_file", "send_from_directory",
        "serve_file", "download_file", "read_dir", "readdir", "listdir", "scandir",
        "file_get_contents", "file_put_contents", "fopen", "include_file", "require_file",
        "extract_to", "file_input_stream", "file_output_stream", "file_reader", "file_writer",
    ]
    path_callees_comp = _compose_names(
        ["open", "read", "write", "load", "save", "create", "delete", "remove", "copy", "move", "serve", "send", "stream", "extract"],
        ["", "local", "disk", "static", "raw", "archive"],
        ["file", "path", "file_bytes", "file_path", "disk_file", "dir", "archive_path"],
        180, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_PATH, 250, _compose_receivers(train_prefixes, path_stems, rng),
        path_callees_std, SYS_LANGS, [1, 2, 3], p_empty_recv=0.06,
    )
    train += _sample_examples(
        rng, CLS_SINK_PATH, 250, _compose_receivers(train_prefixes, path_stems, rng),
        path_callees_comp, SYS_LANGS, [1, 2, 3], p_empty_recv=0.10,
    )
    train += _sample_examples(
        rng, CLS_SINK_PATH, 50,
        [("res", "HttpResponse"), ("resp", "HttpResponse"), ("response", "HttpResponse")],
        ["send_file", "send_from_directory", "serve_file", "download_file", "stream_file"],
        WEB_LANGS, [1, 2], p_empty_recv=0.0,
    )

    val += _sample_examples(
        rng, CLS_SINK_PATH, 95,
        _compose_receivers(val_prefixes, [("fs", "LocalFileSystem"), ("disk", "DiskStorage"), ("dir", "DirectoryFs"), ("file_store", "FileStore"), ("zip", "ZipArchive")], rng, 40),
        [
            "load_disk_file", "read_local_file", "write_disk_file", "open_local_path",
            "delete_disk_file", "serve_static_file", "send_local_file", "extract_archive_path",
            "create_disk_file", "copy_local_file", "remove_disk_path", "read_file_bytes",
            "save_local_file", "stream_disk_file", "open_disk_file", "write_local_path",
        ],
        SYS_LANGS, [1, 2, 3], p_empty_recv=0.05,
    )

    # -------------------------------------------------------------------------
    # Class 7: SINK_SSRF
    # -------------------------------------------------------------------------
    ssrf_stems = [
        ("http", "HttpClient"), ("https", "HttpsClient"), ("http_client", "HttpClient"),
        ("httpclient", "HttpClient"), ("requests", "Requests"), ("urllib", "Urllib"),
        ("urllib3", "PoolManager"), ("aiohttp", "ClientSession"), ("httpx", "AsyncClient"),
        ("axios", "AxiosInstance"), ("got", "GotClient"), ("superagent", "SuperAgent"),
        ("rest_template", "RestTemplate"), ("web_client", "WebClient"), ("okhttp", "OkHttpClient"),
        ("curl", "CurlHandle"), ("net_http", "HttpClient"), ("reqwest", "ReqwestClient"),
        ("hyper", "HyperClient"), ("faraday", "FaradayConn"), ("guzzle", "GuzzleClient"),
        ("url_conn", "HttpURLConnection"), ("proxy_client", "HttpProxy"),
    ]
    ssrf_callees_std = [
        "get", "post", "put", "delete", "patch", "head", "request", "fetch",
        "fetch_url", "urlopen", "urlretrieve", "open_connection", "open_stream",
        "get_for_object", "get_for_entity", "post_for_object", "exchange",
        "send_request", "do_request", "http_get", "http_post", "http_request",
        "curl_exec", "curl_init", "dial", "connect_url",
    ]
    ssrf_callees_comp = _compose_names(
        ["fetch", "get", "post", "send", "request", "download", "invoke", "call", "proxy", "forward", "open", "http"],
        ["", "http", "remote", "external", "outbound", "get", "post"],
        ["url", "endpoint", "http_url", "request", "http_resource", "remote_url"],
        180, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_SSRF, 240, _compose_receivers(train_prefixes, ssrf_stems, rng),
        ssrf_callees_std, WEB_LANGS, [1, 2, 3], p_url=0.52, p_empty_recv=0.05,
    )
    train += _sample_examples(
        rng, CLS_SINK_SSRF, 260, _compose_receivers(train_prefixes, ssrf_stems, rng),
        ssrf_callees_comp, WEB_LANGS, [1, 2, 3], p_url=0.50, p_empty_recv=0.10,
    )

    val += _sample_examples(
        rng, CLS_SINK_SSRF, 95,
        _compose_receivers(val_prefixes, [("http", "OutboundHttpClient"), ("http_client", "HttpFetcher"), ("proxy_http", "ProxyHttpClient"), ("fetcher", "WebFetcher")], rng, 40),
        [
            "fetch_remote_url", "send_outbound_request", "http_get_url", "post_remote_endpoint",
            "fetch_http_resource", "invoke_remote_url", "proxy_http_url", "download_remote_url",
            "request_remote_url", "open_http_url", "call_remote_endpoint", "fetch_external_url",
            "forward_http_url", "send_http_url", "get_remote_url", "http_fetch_url",
        ],
        WEB_LANGS, [1, 2, 3], p_url=0.50, p_empty_recv=0.05,
    )

    # -------------------------------------------------------------------------
    # Class 8: SINK_DESER
    # -------------------------------------------------------------------------
    deser_stems = [
        ("pickle", "Pickle"), ("cpickle", "Pickle"), ("dill", "Dill"),
        ("shelve", "Shelve"), ("marshal", "Marshal"), ("yaml", "Yaml"),
        ("ruamel", "Yaml"), ("ois", "ObjectInputStream"), ("object_input_stream", "ObjectInputStream"),
        ("object_input", "ObjectInput"), ("xstream", "XStream"), ("kryo", "Kryo"),
        ("hessian", "HessianInput"), ("binary_formatter", "BinaryFormatter"),
        ("soap_formatter", "SoapFormatter"), ("los_formatter", "LosFormatter"),
        ("node_serialize", "NodeSerialize"), ("fastjson", "FastJson"),
        ("deserializer", "ObjectDeserializer"), ("serializer", "BinarySerializer"),
    ]
    deser_callees_std = [
        "loads", "load", "unpickle", "unpickler", "unsafe_load", "unsafe_load_all",
        "full_load", "unserialize", "read_object", "read_unshared", "read_resolve",
        "deserialize", "from_xml", "read_class_and_object", "parse_object",
        "enable_default_typing", "activate_default_typing", "pickle_loads", "marshal_loads",
    ]
    deser_callees_comp = _compose_names(
        ["deserialize", "unpickle", "unserialize", "load", "read", "decode", "restore", "unmarshal", "marshal"],
        ["", "unsafe", "raw", "binary", "pickle", "yaml", "serialized", "java"],
        ["object", "obj", "payload", "bytes", "pickle", "yaml", "data", "loads"],
        170, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_DESER, 230, _compose_receivers(train_prefixes, deser_stems, rng),
        deser_callees_std, WEB_LANGS, [0, 1, 2], p_empty_recv=0.06,
    )
    train += _sample_examples(
        rng, CLS_SINK_DESER, 250, _compose_receivers(train_prefixes, deser_stems, rng),
        deser_callees_comp, WEB_LANGS, [0, 1, 2], p_empty_recv=0.10,
    )

    val += _sample_examples(
        rng, CLS_SINK_DESER, 95,
        _compose_receivers(val_prefixes, [("pickle", "PickleCodec"), ("ois", "ObjectInputStream"), ("deser", "BinaryDeserializer"), ("yaml", "YamlLoader"), ("marshal", "MarshalCodec"), ("xstream", "XStreamCodec")], rng, 40),
        [
            "unpickle_payload", "deserialize_payload", "load_unsafe_yaml", "read_serialized_object",
            "unserialize_data", "decode_serialized_object", "unsafe_deserialize", "load_pickle_bytes",
            "restore_serialized_obj", "marshal_load_bytes", "read_java_object", "deserialize_raw_bytes",
            "unpickle_object", "load_raw_yaml", "deserialize_binary", "unmarshal_object",
        ],
        WEB_LANGS, [0, 1, 2], p_empty_recv=0.05,
    )

    # -------------------------------------------------------------------------
    # Class 9: SINK_XXE
    # -------------------------------------------------------------------------
    xxe_stems = [
        ("xml", "XmlModule"), ("xml_parser", "XmlParser"), ("etree", "ElementTree"),
        ("lxml", "LxmlEtree"), ("element_tree", "ElementTree"), ("minidom", "MiniDom"),
        ("pulldom", "PullDom"), ("sax", "SaxParser"), ("sax_parser", "SAXParser"),
        ("dom_parser", "DOMParser"), ("document_builder", "DocumentBuilder"),
        ("doc_builder", "DocumentBuilder"), ("xml_reader", "XMLReader"),
        ("xml_input", "XMLInputFactory"), ("stax", "StaxParser"), ("xerces", "XercesParser"),
        ("libxml", "LibXml"), ("nokogiri", "NokogiriXml"), ("rexml", "RexmlDoc"),
        ("simplexml", "SimpleXml"), ("dom_document", "DOMDocument"), ("xml_document", "XmlDocument"),
        ("soap_parser", "SoapXmlParser"),
    ]
    xxe_callees_std = [
        "parse", "parse_xml", "parse_string", "parse_from_string", "fromstring",
        "from_string", "iterparse", "parse_file", "load_xml", "read_xml",
        "simplexml_load_string", "simplexml_load_file", "create_xml_stream_reader",
        "create_xml_event_reader", "unmarshal_xml", "decode_xml", "parse_doc",
        "parse_document", "parse_soap", "xml_parse", "xml_parse_into_struct",
    ]
    xxe_callees_comp = _compose_names(
        ["parse", "load", "read", "decode", "ingest", "unmarshal", "from"],
        ["", "xml", "dom", "sax", "soap"],
        ["xml", "xml_doc", "xml_string", "xml_file", "xml_stream", "xml_payload", "xml_tree", "doc", "document"],
        160, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_XXE, 220, _compose_receivers(train_prefixes, xxe_stems, rng),
        xxe_callees_std, WEB_LANGS, [1, 2], p_empty_recv=0.05,
    )
    train += _sample_examples(
        rng, CLS_SINK_XXE, 230, _compose_receivers(train_prefixes, xxe_stems, rng),
        xxe_callees_comp, WEB_LANGS, [1, 2], p_empty_recv=0.10,
    )

    val += _sample_examples(
        rng, CLS_SINK_XXE, 90,
        _compose_receivers(val_prefixes, [("xml", "XmlDocumentBuilder"), ("sax_xml", "XmlSaxParser"), ("dom_xml", "DomXmlParser"), ("xml_reader", "XmlReader"), ("etree", "ElementTreeParser")], rng, 40),
        [
            "ingest_xml_doc", "parse_xml_payload", "load_xml_string", "read_xml_document",
            "parse_soap_xml", "from_xml_string", "decode_xml_body", "parse_xml_tree",
            "load_xml_buffer", "parse_xml_stream", "read_xml_payload", "parse_dom_xml",
        ],
        WEB_LANGS, [1, 2], p_empty_recv=0.05,
    )

    # -------------------------------------------------------------------------
    # Class 10: SINK_LDAPI
    # -------------------------------------------------------------------------
    ldap_stems = [
        ("ldap", "LdapConnection"), ("ldap_conn", "LdapConnection"), ("ldap_client", "LdapClient"),
        ("ldap_ctx", "DirContext"), ("dir_ctx", "DirContext"), ("dir_context", "DirContext"),
        ("initial_dir_context", "InitialDirContext"), ("ldap_template", "LdapTemplate"),
        ("ad_client", "ActiveDirectoryClient"), ("directory", "DirectorySearcher"),
        ("directory_searcher", "DirectorySearcher"), ("ldap_searcher", "LdapSearcher"),
        ("ldap3", "LdapConnection"), ("net_ldap", "NetLdap"), ("ldapjs", "LdapClient"),
    ]
    ldap_callees_std = [
        "search", "search_s", "search_st", "search_ext", "search_ext_s",
        "search_filter", "ldap_search", "ldap_bind", "ldap_list", "ldap_read",
        "bind", "simple_bind", "simple_bind_s", "authenticate", "lookup",
        "modify", "modify_s", "add_s", "delete_s", "compare_s",
    ]
    ldap_callees_comp = _compose_names(
        ["search", "query", "bind", "lookup", "find", "filter", "resolve", "authenticate"],
        ["", "ldap", "dir", "directory"],
        ["ldap", "filter", "dn", "ldap_filter", "ldap_dn", "entries", "users", "tree", "entry"],
        160, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_LDAPI, 215, _compose_receivers(train_prefixes, ldap_stems, rng),
        ldap_callees_std, WEB_LANGS, [1, 2, 3, 4], p_empty_recv=0.05,
    )
    train += _sample_examples(
        rng, CLS_SINK_LDAPI, 225, _compose_receivers(train_prefixes, ldap_stems, rng),
        ldap_callees_comp, WEB_LANGS, [1, 2, 3, 4], p_empty_recv=0.08,
    )

    val += _sample_examples(
        rng, CLS_SINK_LDAPI, 90,
        _compose_receivers(val_prefixes, [("ldap", "LdapDirectory"), ("dir_ctx", "LdapDirContext"), ("ldap_searcher", "LdapSearcher"), ("ldap_conn", "LdapConn")], rng, 40),
        [
            "query_ldap_tree", "search_ldap_filter", "bind_ldap_user", "lookup_ldap_dn",
            "search_directory_dn", "ldap_filter_search", "find_ldap_entry", "query_dir_filter",
            "search_ldap_users", "authenticate_ldap_dn", "resolve_ldap_entry", "ldap_query_s",
        ],
        WEB_LANGS, [1, 2, 3, 4], p_empty_recv=0.05,
    )

    # -------------------------------------------------------------------------
    # Class 11: SINK_XPATHI
    # -------------------------------------------------------------------------
    xpath_stems = [
        ("xpath", "XPath"), ("xpath_expr", "XPathExpression"), ("xpath_eval", "XPathEvaluator"),
        ("xpath_engine", "XPathEngine"), ("xml_doc", "XmlDocument"), ("xml_node", "XmlNode"),
        ("dom_doc", "DOMDocument"), ("navigator", "XPathNavigator"),
        ("xpath_navigator", "XPathNavigator"), ("dom_xpath", "DOMXPath"), ("xml_tree", "XmlTree"),
        ("xml_xpath", "XmlXPath"),
    ]
    xpath_callees_std = [
        "evaluate", "eval_xpath", "eval_expr", "compile", "xpath",
        "select_nodes", "select_single_node", "select_xml_nodes", "xpath_query",
        "xpath_eval", "xpath_select", "at_xpath", "evaluate_expression", "compile_xpath",
        "find_by_xpath",
    ]
    xpath_callees_comp = _compose_names(
        ["eval", "evaluate", "compile", "select", "query", "find", "match", "run", "exec"],
        ["", "xpath", "single", "by", "xml"],
        ["xpath", "xpath_expr", "xpath_nodes", "xpath_query", "xpath_node", "nodes", "expr", "selector"],
        170, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_XPATHI, 215, _compose_receivers(train_prefixes, xpath_stems, rng),
        xpath_callees_std, WEB_LANGS, [1, 2, 3], p_empty_recv=0.06,
    )
    train += _sample_examples(
        rng, CLS_SINK_XPATHI, 235, _compose_receivers(train_prefixes, xpath_stems, rng),
        xpath_callees_comp, WEB_LANGS, [1, 2, 3], p_empty_recv=0.12,
    )

    val += _sample_examples(
        rng, CLS_SINK_XPATHI, 90,
        _compose_receivers(val_prefixes, [("xpath", "XPathEvaluator"), ("xpath_nav", "XPathNavigator"), ("xpath_engine", "XPathCompiler"), ("xml_xpath", "XmlXPath")], rng, 40),
        [
            "eval_xpath_selector", "compile_xpath_expr", "select_xpath_nodes", "run_xpath_query",
            "evaluate_xpath_expr", "select_single_xpath", "query_xpath_nodes", "find_by_xpath",
            "exec_xpath_expr", "xpath_evaluate", "match_xpath_node", "select_xml_nodes",
        ],
        WEB_LANGS, [1, 2, 3], p_empty_recv=0.05,
    )

    # -------------------------------------------------------------------------
    # Class 12: SINK_CODEI
    # -------------------------------------------------------------------------
    code_stems = [
        ("vm", "VmModule"), ("script", "ScriptEngine"), ("script_engine", "ScriptEngine"),
        ("js_engine", "JsEngine"), ("groovy", "GroovyShell"), ("groovy_shell", "GroovyShell"),
        ("spel", "SpelExpressionParser"), ("ognl", "Ognl"), ("mvel", "MVEL"),
        ("jexl", "JexlEngine"), ("importlib", "ImportLib"), ("builtins", "Builtins"),
        ("evaluator", "CodeEvaluator"), ("interpreter", "Interpreter"),
        ("sandbox", "ScriptSandbox"), ("code_runner", "CodeRunner"), ("class_loader", "ClassLoader"),
    ]
    code_callees_std = [
        "eval", "exec", "eval_code", "exec_code", "evaluate_script", "eval_script",
        "run_script", "run_in_context", "run_in_new_context", "run_in_this_context",
        "compile_function", "compile_code", "import_module", "__import__",
        "dynamic_import", "load_class", "for_name", "instance_eval", "class_eval",
        "module_eval", "create_function", "parse_expression",
    ]
    code_callees_comp = _compose_names(
        ["eval", "exec", "execute", "evaluate", "run", "compile", "import", "load", "invoke"],
        ["", "dynamic", "user", "raw", "js", "groovy", "vm"],
        ["code", "script", "code_str", "script_body", "module", "class", "eval", "script_code"],
        170, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_CODEI, 230, _compose_receivers(train_prefixes, code_stems, rng),
        code_callees_std, WEB_LANGS, [1, 2, 3], p_empty_recv=0.12,
    )
    train += _sample_examples(
        rng, CLS_SINK_CODEI, 240, _compose_receivers(train_prefixes, code_stems, rng),
        code_callees_comp, WEB_LANGS, [1, 2, 3], p_empty_recv=0.16,
    )

    val += _sample_examples(
        rng, CLS_SINK_CODEI, 90,
        _compose_receivers(val_prefixes, [("vm", "ScriptVm"), ("script_eval", "ScriptEvaluator"), ("interp", "CodeInterpreter"), ("code_loader", "DynamicLoader")], rng, 40),
        [
            "exec_dynamic_script", "eval_user_code", "run_script_code", "evaluate_code_str",
            "import_dynamic_module", "load_dynamic_class", "exec_script_body", "eval_js_code",
            "compile_and_eval", "run_in_vm_context", "eval_groovy_script", "execute_user_script",
        ],
        WEB_LANGS, [1, 2, 3], p_empty_recv=0.10,
    )

    # -------------------------------------------------------------------------
    # Class 13: SINK_REDIRECT
    # -------------------------------------------------------------------------
    redir_stems = [
        ("res", "HttpResponse"), ("resp", "HttpResponse"), ("response", "HttpServletResponse"),
        ("http_resp", "HttpResponse"), ("http_response", "HttpResponse"),
        ("router", "Router"), ("flask", "Flask"), ("django", "DjangoShortcuts"),
        ("servlet_resp", "HttpServletResponse"), ("ctx", "HttpContext"),
        ("web_ctx", "WebContext"), ("window", "Window"), ("location", "Location"),
    ]
    redir_callees_std = [
        "redirect", "send_redirect", "redirect_to", "http_redirect",
        "permanent_redirect", "temporary_redirect", "redirect_permanent",
        "redirect_external", "redirect_url", "set_location", "assign_location",
        "replace_location", "navigate_to", "see_other", "moved_permanently",
    ]
    redir_callees_comp = _compose_names(
        ["send", "emit", "write", "respond", "issue", "do", "http", "assign", "forward", "navigate"],
        ["", "http", "location", "url", "external", "client", "302", "with"],
        ["redirect", "redirect_url", "redirect_to", "location"],
        150, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_REDIRECT, 215, _compose_receivers(train_prefixes, redir_stems, rng),
        redir_callees_std, WEB_LANGS, [1, 2, 3], p_url=0.52, p_empty_recv=0.08,
    )
    train += _sample_examples(
        rng, CLS_SINK_REDIRECT, 225, _compose_receivers(train_prefixes, redir_stems, rng),
        redir_callees_comp, WEB_LANGS, [1, 2, 3], p_url=0.50, p_empty_recv=0.10,
    )

    val += _sample_examples(
        rng, CLS_SINK_REDIRECT, 90,
        _compose_receivers(val_prefixes, [("resp", "HttpResponse"), ("servlet_resp", "ServletResponse"), ("router", "HttpRouter"), ("location", "WindowLocation")], rng, 40),
        [
            "send_location_redirect", "redirect_client", "emit_http_redirect", "redirect_to_url",
            "respond_with_redirect", "send_302_redirect", "redirect_user", "write_http_redirect",
            "assign_redirect_url", "navigate_redirect", "http_send_redirect", "issue_url_redirect",
        ],
        WEB_LANGS, [1, 2, 3], p_url=0.50, p_empty_recv=0.06,
    )

    # -------------------------------------------------------------------------
    # Class 14: SINK_HEADER_LOG
    # -------------------------------------------------------------------------
    hdr_stems = [
        ("res", "HttpResponse"), ("resp", "HttpResponse"), ("response", "HttpServletResponse"),
        ("http_resp", "HttpResponse"), ("http_response", "HttpResponse"),
        ("headers", "ResponseHeaders"), ("resp_headers", "HttpHeaders"),
        ("response_headers", "HttpHeaders"), ("servlet_resp", "HttpServletResponse"),
        ("http_headers", "HttpHeaders"), ("ctx", "HttpContext"), ("reply", "HttpReply"),
        ("header_map", "HeaderMap"),
    ]
    hdr_callees_std = [
        "set_header", "add_header", "append_header", "put_header", "write_header",
        "set_raw_header", "add_raw_header", "set_response_header", "add_response_header",
        "send_header", "set_int_header", "add_cookie", "set_cookie",
        "set_content_disposition", "set_content_type", "header",
    ]
    hdr_callees_comp = _compose_names(
        ["set", "add", "append", "put", "write", "emit", "attach", "insert", "send", "push"],
        ["", "http", "resp", "response", "raw", "custom", "cookie"],
        ["header", "http_header", "response_header", "cookie_header", "crlf_header"],
        150, rng,
    )
    train += _sample_examples(
        rng, CLS_SINK_HEADER_LOG, 215, _compose_receivers(train_prefixes, hdr_stems, rng),
        hdr_callees_std, WEB_LANGS, [1, 2, 3], p_empty_recv=0.05,
    )
    train += _sample_examples(
        rng, CLS_SINK_HEADER_LOG, 225, _compose_receivers(train_prefixes, hdr_stems, rng),
        hdr_callees_comp, WEB_LANGS, [1, 2, 3], p_empty_recv=0.08,
    )

    val += _sample_examples(
        rng, CLS_SINK_HEADER_LOG, 90,
        _compose_receivers(val_prefixes, [("resp", "HttpResponse"), ("reply", "ResponseWriter"), ("headers", "HttpResponseHeaders"), ("hdr_map", "HttpHeaderMap")], rng, 40),
        [
            "append_http_header", "write_response_header", "set_custom_header", "add_resp_header",
            "emit_http_header", "attach_header", "insert_http_header", "set_cookie_header",
            "add_custom_header", "put_http_header", "send_response_header", "write_raw_header",
        ],
        WEB_LANGS, [1, 2, 3], p_empty_recv=0.05,
    )

    # -------------------------------------------------------------------------
    # Class 15: PROPAGATOR
    # -------------------------------------------------------------------------
    prop_stems = [
        ("str", "String"), ("string", "String"), ("text", "String"), ("s", "str"),
        ("buf", "StringBuffer"), ("buffer", "ByteBuffer"), ("sb", "StringBuilder"),
        ("string_builder", "StringBuilder"), ("bytes", "Bytes"), ("byte_array", "ByteArray"),
        ("path", "Path"), ("filepath", "Filepath"), ("os_path", "OsPath"),
        ("base64", "Base64"), ("b64", "Base64"), ("hex", "Hex"), ("utf8", "Utf8"),
        ("fmt", "Fmt"), ("opt", "Option"), ("result", "Result"),
        ("strings", "Strings"), ("str_util", "StringUtils"),
    ]
    prop_callees_std = [
        "trim", "trim_start", "trim_end", "trim_left", "trim_right", "strip",
        "lstrip", "rstrip", "lower", "upper", "to_lower", "to_upper", "to_lower_case",
        "to_upper_case", "to_ascii_lowercase", "to_ascii_uppercase", "capitalize",
        "title", "replace", "replace_all", "replace_first", "substring", "substr",
        "slice", "concat", "append", "prepend", "push_str", "join", "split", "rsplit",
        "format", "sprintf", "snprintf", "pad_start", "pad_end", "pad_left", "pad_right",
        "zfill", "encode", "decode", "b64encode", "b64decode", "encode_base64",
        "decode_base64", "to_base64", "from_base64", "hex_encode", "hex_decode",
        "unquote", "unquote_plus", "decode_uri_component", "decode_uri", "from_utf8",
        "to_utf8", "as_bytes", "as_str", "to_string", "into_string", "value_of",
        "clone", "dup", "unwrap", "unwrap_or", "unwrap_or_default", "coalesce",
        "normalize", "chomp", "chop", "repeat", "reverse", "path_join", "join_path",
        "trim_lower", "strip_lower", "dedent", "indent",
    ]
    prop_callees_comp = _compose_names(
        ["trim", "strip", "concat", "join", "format", "decode", "encode", "slice", "append", "clone", "unwrap", "replace", "normalize", "base64", "to"],
        ["", "utf8", "str", "string", "text", "base64", "whitespace", "lower", "upper", "sub", "and"],
        ["str", "string", "text", "bytes", "substring", "segments", "lower", "lowercase", "decode", "encode", "whitespace"],
        180, rng,
    )
    train += _sample_examples(
        rng, CLS_PROPAGATOR, 250, _compose_receivers(train_prefixes, prop_stems, rng),
        prop_callees_std, SYS_LANGS, [0, 1, 2, 3], p_empty_recv=0.06,
    )
    train += _sample_examples(
        rng, CLS_PROPAGATOR, 260, _compose_receivers(train_prefixes, prop_stems, rng),
        prop_callees_comp, SYS_LANGS, [0, 1, 2, 3], p_empty_recv=0.10,
    )

    val += _sample_examples(
        rng, CLS_PROPAGATOR, 95,
        _compose_receivers(val_prefixes, [("str", "String"), ("text", "TextHelper"), ("buf", "StringBuilder"), ("bytes", "ByteSlice"), ("b64", "Base64Codec"), ("opt", "OptionString")], rng, 40),
        [
            "trim_and_lower", "strip_whitespace", "concat_strings", "join_segments",
            "format_string", "decode_utf8_bytes", "encode_utf8_str", "base64_decode_str",
            "base64_encode_str", "slice_substring", "append_text", "clone_string",
            "unwrap_string", "to_lowercase_str", "replace_substring", "normalize_text",
        ],
        SYS_LANGS, [0, 1, 2, 3], p_empty_recv=0.06,
    )

    # -------------------------------------------------------------------------
    # Class 0: NONE — Coherent, Zero-Contradiction Hard Negatives + Neutral APIs
    # -------------------------------------------------------------------------
    # Sub-family 0A: Safe SQL / Parameterized / Prepared / ORM / 0-arg execute
    train += _sample_examples(
        rng, CLS_NONE, 280,
        _compose_receivers(train_prefixes, [
            ("db", "Database"), ("conn", "DbConnection"), ("stmt", "PreparedStatement"),
            ("prepared_stmt", "PreparedStatement"), ("sql", "SqlBuilder"), ("orm", "OrmRepo"),
            ("repo", "UserRepository"), ("tx", "Transaction"), ("cursor", "Cursor"),
        ], rng, 60),
        [
            "prepare", "prepare_statement", "prepare_call", "prepare_query", "prepare_parameterized",
            "bind", "bind_param", "bind_value", "bind_named", "bind_parameter",
            "set_string", "set_int", "set_long", "set_parameter", "add_parameter",
            "escape_string", "quote_ident", "quote_literal", "mysqli_real_escape_string",
            "pg_escape_string", "sanitize_sql", "escape_sql", "find_by_id", "get_by_pk",
            "where_eq", "count_rows", "begin_transaction", "commit", "rollback",
            "close_cursor", "fetch_one", "fetch_all", "next_row", "migrate_schema",
            "validate_sql_ident", "bind_arg",
        ],
        WEB_LANGS, [0, 1, 2, 3], p_sql=0.22, p_empty_recv=0.05, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 100,
        [("prepared_stmt", "PreparedStatement"), ("pstmt", "PreparedStatement"), ("ps", "PreparedStatement"), ("bound_stmt", "PreparedStatement")],
        ["execute_query", "execute_update", "execute"],
        ["java", "csharp", "php", "go", "python"], [0], p_empty_recv=0.0, is_hard_negative=True,
    )

    # Sub-family 0B: Shell sanitizers + Non-shell exec/run (regex, worker, thread, job, pipeline)
    train += _sample_examples(
        rng, CLS_NONE, 120,
        [("shlex", "Shlex"), ("shell_escaper", "ShellSanitizer"), ("cmd_guard", "CommandValidator")],
        ["quote", "split", "escapeshellarg", "escapeshellcmd", "escape_shell_arg", "quote_arg", "validate_command", "sanitize_cmd_arg", "escape_cmd", "quote_shell"],
        SYS_LANGS, [1, 2], p_bash=0.18, p_cond=0.12, p_empty_recv=0.10, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 220,
        [
            ("regex", "Regex"), ("re", "Regex"), ("pattern", "Pattern"), ("thread", "Thread"),
            ("task", "Task"), ("worker", "Worker"), ("worker_pool", "WorkerPool"), ("job", "Job"),
            ("scheduler", "Scheduler"), ("pipeline", "Pipeline"), ("workflow", "Workflow"),
            ("future", "Future"), ("executor", "ThreadPoolExecutor"), ("server", "HttpServer"),
            ("app", "Application"),
        ],
        [
            "exec", "match", "search", "compile", "run", "submit", "execute", "execute_pipeline",
            "run_job", "submit_task", "start", "stop", "join", "await", "cancel", "schedule",
        ],
        SYS_LANGS, [0, 1, 2], p_cond=0.15, p_empty_recv=0.0, is_hard_negative=True,
    )

    # Sub-family 0C: HTML sanitizers + Loggers + Safe JSON/Status responses
    train += _sample_examples(
        rng, CLS_NONE, 170,
        [
            ("html", "HtmlEscaper"), ("cgi", "Cgi"), ("markupsafe", "MarkupSafe"),
            ("dompurify", "DOMPurify"), ("bleach", "Bleach"), ("esapi", "EsapiEncoder"),
            ("sanitizer", "HtmlSanitizer"), ("encoder", "OutputEncoder"), ("markup_esc", "HtmlEscaper"),
        ],
        [
            "escape", "escape_html", "escape_text", "encode_for_html", "encode_for_html_attribute",
            "encode_for_javascript", "sanitize", "sanitize_html", "clean", "strip_tags",
            "strip_html", "purify", "encode_html", "escape_markup", "sanitize_markup",
        ],
        WEB_LANGS, [1, 2], p_html=0.22, p_empty_recv=0.08, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 160,
        [("logger", "Logger"), ("log", "Logger"), ("console", "Console"), ("audit_log", "AuditLogger")],
        ["info", "debug", "warn", "error", "trace", "log", "log_info", "log_debug", "log_warn", "log_error"],
        SYS_LANGS, [1, 2, 3], p_sql=0.06, p_html=0.06, p_bash=0.05, p_empty_recv=0.0, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 150,
        [("res", "HttpResponse"), ("resp", "HttpResponse"), ("response", "HttpResponse"), ("json_resp", "JsonResponse"), ("el", "Element"), ("doc", "Document")],
        ["send_status", "set_status", "set_http_status", "status", "json", "send_json", "write_json", "set_text_content", "create_text_node"],
        WEB_LANGS, [1, 2], p_empty_recv=0.0, is_hard_negative=True,
    )

    # Sub-family 0D: Path sanitizers + Safe file lifecycle (close/flush/stat/exists) + Non-FS open
    train += _sample_examples(
        rng, CLS_NONE, 200,
        [("path", "Path"), ("os_path", "OsPath"), ("filepath", "Filepath"), ("werkzeug", "WerkzeugUtils"), ("path_guard", "PathValidator"), ("fs_guard", "PathSanitizer")],
        [
            "basename", "base_name", "get_basename", "extract_basename", "secure_filename",
            "sanitize_filename", "realpath", "canonicalize", "is_safe_path", "validate_path",
            "abspath", "extname", "dirname", "exists", "file_exists", "is_dir", "is_file",
            "stat", "lstat", "check_traversal", "sanitize_path", "clean_filename",
        ],
        SYS_LANGS, [1, 2], p_cond=0.25, p_empty_recv=0.08, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 110,
        [("file", "File"), ("stream", "Stream"), ("reader", "Reader"), ("writer", "Writer")],
        ["close", "flush", "seek", "tell", "is_open", "is_closed"],
        SYS_LANGS, [0, 1], p_cond=0.15, p_empty_recv=0.0, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 60,
        [("dialog", "Dialog"), ("modal", "Modal"), ("circuit_breaker", "CircuitBreaker"), ("popover", "Popover"), ("dropdown", "Dropdown")],
        ["open", "close", "toggle", "show", "hide"],
        WEB_LANGS, [0, 1], p_empty_recv=0.0, is_hard_negative=True,
    )

    # Sub-family 0E: URL / SSRF / Redirect / Header validators & encoders
    train += _sample_examples(
        rng, CLS_NONE, 260,
        [
            ("url", "UrlValidator"), ("uri", "UriHelper"), ("urllib", "UrlParse"),
            ("ssrf_guard", "SsrfGuard"), ("host_checker", "HostAllowlist"),
            ("redirect_guard", "RedirectValidator"), ("header_util", "HeaderSanitizer"),
            ("cors", "CorsPolicy"), ("http_guard", "UrlGuard"), ("hdr_sanitizer", "HeaderSanitizer"),
        ],
        [
            "validate_url", "validate_host", "is_safe_url", "is_allowed_host", "is_allowed_origin",
            "check_allowlist", "allow_host", "parse_url", "urlparse", "encode_uri_component",
            "quote", "url_encode", "encode_url", "encode_url_param", "get_hostname", "strip_scheme",
            "is_https", "is_safe_redirect", "validate_redirect", "check_redirect_host",
            "strip_crlf", "strip_header_crlf", "sanitize_header", "remove_newlines", "escape_header_value",
        ],
        WEB_LANGS, [1, 2], p_url=0.38, p_cond=0.35, p_empty_recv=0.06, is_hard_negative=True,
    )

    # Sub-family 0F: Safe deserializers (COHERENT pairs! yaml ONLY with safe_load!)
    train += _sample_examples(
        rng, CLS_NONE, 160,
        [("yaml", "Yaml"), ("ruamel", "Yaml"), ("safe_yaml", "SafeYaml"), ("config_yaml", "YamlConfig"), ("yaml_util", "SafeYamlLoader")],
        ["safe_load", "safe_load_all", "safe_load_config", "safe_yaml_load", "safe_parse_yaml", "safe_dump", "load_safe", "safe_parse", "safe_read_yaml"],
        WEB_LANGS, [1, 2], p_empty_recv=0.06, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 250,
        [("json", "Json"), ("serde_json", "SerdeJson"), ("json_lib", "JsonCodec"), ("toml", "Toml"), ("csv", "Csv"), ("ini", "Ini"), ("config", "Config")],
        [
            "loads", "load", "parse", "unmarshal", "from_str", "parse_json", "decode_json",
            "read_json_obj", "decode_json_obj", "load_json_obj", "parse_toml", "load_toml",
            "parse_csv", "stringify", "dumps", "marshal", "read_json",
        ],
        SYS_LANGS, [1, 2], p_outref=0.08, p_empty_recv=0.06, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 140,
        [("int", "Integer"), ("integer", "Integer"), ("long", "Long"), ("double", "Double"), ("strconv", "Strconv"), ("uuid", "UUID"), ("ip", "IpAddr")],
        ["parse", "parse_int", "parse_long", "parse_float", "parse_double", "parse_boolean", "atoi", "from_string", "parse_uuid", "parse_ip", "parse_int64"],
        SYS_LANGS, [1, 2], p_empty_recv=0.08, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 150,
        [("defusedxml", "DefusedXml"), ("xml_cfg", "XmlSecurityConfig"), ("factory", "DocumentBuilderFactory"), ("ldap_util", "LdapSanitizer"), ("xpath_util", "XPathEscaper")],
        ["set_feature", "disable_external_entities", "disallow_doctype", "escape_filter_chars", "escape_dn_chars", "escape_ldap", "sanitize_ldap_filter", "escape_xpath", "sanitize_xpath", "safe_parse"],
        WEB_LANGS, [1, 2], p_empty_recv=0.05, is_hard_negative=True,
    )

    # Sub-family 0G: Date/Time, Collections, Cache, Math, Metrics, Crypto, String Predicates
    train += _sample_examples(
        rng, CLS_NONE, 130,
        [("date", "DateTime"), ("time", "Time"), ("datetime", "DateTime"), ("clock", "Clock"), ("calendar", "Calendar"), ("duration", "Duration"), ("instant", "Instant"), ("date_fmt", "DateFormatter")],
        ["now", "format", "format_date", "format_iso", "parse", "sleep", "since", "elapsed", "add_days", "to_iso", "timestamp", "diff"],
        SYS_LANGS, [0, 1, 2], p_empty_recv=0.0, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 360,
        [
            ("list", "ArrayList"), ("vec", "Vec"), ("array", "Array"), ("slice", "Slice"),
            ("map", "HashMap"), ("dict", "Dict"), ("hash_map", "HashMap"), ("table", "HashTable"),
            ("set", "HashSet"), ("cache", "LruCache"), ("store", "MemoryStore"),
            ("registry", "Registry"), ("opts", "Options"), ("math", "Math"),
            ("metrics", "Metrics"), ("counter", "Counter"), ("tracer", "Tracer"), ("span", "Span"),
            ("hash", "Sha256"), ("hmac", "Hmac"), ("bcrypt", "Bcrypt"), ("argon2", "Argon2"),
            ("crypto", "Crypto"), ("tls", "TlsConfig"), ("atomic", "AtomicInt"), ("optional", "Optional"),
        ],
        [
            "get", "set", "put", "add", "push", "pop", "len", "size", "clear", "sort",
            "is_empty", "remove", "delete", "contains", "contains_key", "contains_entry",
            "has", "keys", "values", "entries", "items", "setdefault", "update", "insert",
            "evict", "ttl", "abs", "min", "max", "floor", "ceil", "round", "sqrt", "pow",
            "clamp", "increment", "inc", "gauge", "histogram", "start_span", "finish",
            "sha256", "verify", "hash", "random_bytes", "verify_cert", "binary_search",
            "filter", "is_valid", "is_null", "assert_eq", "check", "lookup", "lookup_key",
            "lookup_entry", "lookup_value", "get_by_key", "get_entry",
        ],
        SYS_LANGS, [0, 1, 2, 3], p_cond=0.22, p_empty_recv=0.05, is_hard_negative=True,
    )
    train += _sample_examples(
        rng, CLS_NONE, 100,
        [("str", "String"), ("text", "String"), ("s", "str"), ("dom", "Document")],
        ["len", "length", "is_empty", "starts_with", "ends_with", "contains", "includes", "index_of", "find", "count", "equals", "matches", "compare_to", "hash_code", "query_selector"],
        SYS_LANGS, [0, 1, 2], p_cond=0.40, p_empty_recv=0.0, is_hard_negative=True,
    )

    # Sub-family 0H: Broad Neutral Business & General Programming Domain APIs (~1,800 examples)
    # Calibrates all 512 hash buckets against random 3-gram collisions!
    biz_nouns_train = [
        "invoice", "order", "billing", "inventory", "cart", "coupon", "discount", "tax",
        "shipment", "parcel", "freight", "customs", "ledger", "journal", "budget", "payroll",
        "salary", "bonus", "roster", "shift", "schedule", "calendar", "meeting", "alarm",
        "contact", "profile", "account", "member", "tier", "badge", "reward", "points",
        "subscription", "plan", "quota", "limit", "policy", "permission", "role", "grant",
        "ticket", "seat", "flight", "hotel", "booking", "room", "table", "menu", "recipe",
        "patient", "clinic", "dosage", "chart", "course", "lesson", "chapter", "exam", "grade",
        "sensor", "battery", "camera", "audio", "video", "canvas", "sprite", "shader", "mesh",
        "voxel", "physics", "orbit", "planet", "weather", "forecast", "radar", "compass",
        "queue", "broker", "topic", "partition", "offset", "batch", "chunk", "shard", "replica",
        "widget", "layout", "theme", "palette", "font", "icon", "tooltip", "scroll", "zoom",
        "chess", "board", "puzzle", "score", "round", "match", "arena", "guild", "quest",
        "garden", "plant", "soil", "irrigation", "solar", "panel", "inverter", "grid", "meter",
        "transit", "station", "bridge", "tunnel", "highway", "cargo", "crane", "depot", "vault",
        "timber", "quarry", "copper", "bronze", "quartz", "granite", "marble", "velvet", "linen",
    ]
    biz_verbs_train = [
        "calculate", "compute", "estimate", "reconcile", "tally", "aggregate", "summarize",
        "apply", "redeem", "accrue", "allocate", "reserve", "release", "assign", "reassign",
        "activate", "deactivate", "suspend", "resume", "archive", "restore", "expire", "renew",
        "approve", "reject", "escalate", "ack", "nack", "publish", "subscribe", "unsubscribe",
        "enqueue", "dequeue", "throttle", "debounce", "retry", "backoff", "heartbeat", "ping",
        "measure", "calibrate", "balance", "rebalance", "rotate", "pivot", "partition", "compact",
        "rank", "score", "classify", "cluster", "predict", "sample", "shuffle", "permute",
        "advance", "rewind", "pause", "seek", "mute", "unmute", "step_physics", "verify",
        "validate", "audit", "inspect", "diagnose", "check", "is_eligible", "can_access",
        "has_quota", "is_active", "is_expired", "is_ready", "count_active", "list_pending",
        "adjust", "blend", "boost", "carve", "dampen", "drift", "etch", "fold", "glide",
        "hinge", "latch", "nudge", "orbit", "pluck", "quench", "ripple", "sift", "tether",
    ]
    biz_suffixes = ["svc", "mgr", "engine", "repo", "tracker", "calc", "planner", "ctrl", "store", "bus", "ops"]
    for _ in range(1800):
        lang = rng.choice(SYS_LANGS)
        r_noun = rng.choice(biz_nouns_train)
        r_suf = rng.choice(biz_suffixes)
        rec_raw = f"{r_noun}_{r_suf}" if rng.random() < 0.75 else r_noun
        rec_type = _maybe_type(_to_pascal(rec_raw), lang, rng)
        c_verb = rng.choice(biz_verbs_train)
        c_noun = rng.choice(biz_nouns_train)
        callee = _style_for_lang(f"{c_verb}_{c_noun}" if rng.random() < 0.80 else c_verb, lang, rng)
        train.append(
            CallsiteExample(
                callee_name=callee,
                receiver_raw="" if rng.random() < 0.06 else rec_raw,
                receiver_type="" if not rec_raw else rec_type,
                arg_count=rng.choice([0, 1, 2, 3]),
                lang=lang,
                is_in_condition=rng.random() < 0.18,
                label=CLS_NONE,
                is_hard_negative=False,
                is_random_neutral=True,
            )
        )

    # -------------------------------------------------------------------------
    # OOD Validation for Class 0: Coherent Unseen Hard Negatives + Unseen Business
    # -------------------------------------------------------------------------
    val_hn_groups = [
        # Coherent safe SQL / ORM / prepared
        ([("repo_db", "SqlRepo"), ("order_dao", "PreparedDao"), ("sql_builder", "QueryBuilder")],
         ["prepare_parameterized_query", "bind_named_param", "escape_sql_literal", "find_record_by_id", "commit_tx", "rollback_tx", "sanitize_sql_ident"],
         WEB_LANGS, [1, 2], 0.22, 0.0, 0.0, 0.0, 0.05, 55),
        # Coherent 0-arg prepared execute
        ([("prepared_query", "PreparedStatement"), ("compiled_stmt", "PreparedStatement")],
         ["execute_query", "execute_update"],
         ["java", "csharp", "php"], [0], 0.0, 0.0, 0.0, 0.0, 0.0, 35),
        # Coherent HTML sanitizers
        ([("markup_util", "HtmlEscaper"), ("view_sanitizer", "HtmlCleaner")],
         ["escape_html_entities", "sanitize_markup", "strip_html_tags", "encode_html_attr"],
         WEB_LANGS, [1, 2], 0.0, 0.22, 0.0, 0.0, 0.05, 40),
        # Coherent loggers & JSON/status responses
        ([("audit_logger", "AuditLogger")],
         ["debug_message", "info_log", "warn_event"],
         SYS_LANGS, [1, 2], 0.0, 0.0, 0.0, 0.0, 0.0, 25),
        ([("api_resp", "JsonResponse")],
         ["send_json_body", "set_http_status"],
         WEB_LANGS, [1, 2], 0.0, 0.0, 0.0, 0.0, 0.0, 25),
        # Coherent shell sanitizer & non-shell workers
        ([("arg_escaper", "ShellSanitizer")],
         ["quote_shell_arg", "escape_cmd_token"],
         SYS_LANGS, [1, 2], 0.0, 0.0, 0.15, 0.0, 0.05, 25),
        ([("rx_pattern", "CompiledRegex"), ("bg_worker", "WorkerPool"), ("cron_job", "JobScheduler")],
         ["regex_match", "run_background_job", "submit_task", "execute_pipeline"],
         SYS_LANGS, [0, 1, 2], 0.0, 0.0, 0.0, 0.0, 0.10, 40),
        # Coherent path / URL / redirect / header validators
        ([("safe_fs", "PathGuard")],
         ["extract_basename", "validate_safe_path"],
         SYS_LANGS, [1, 2], 0.0, 0.0, 0.0, 0.0, 0.20, 25),
        ([("ssrf_checker", "UrlAllowlist")],
         ["validate_target_url", "is_allowed_origin", "encode_url_param"],
         WEB_LANGS, [1, 2], 0.0, 0.0, 0.0, 0.35, 0.30, 30),
        ([("redir_checker", "RedirectGuard")],
         ["is_safe_redirect_url", "validate_redirect_host"],
         WEB_LANGS, [1, 2], 0.0, 0.0, 0.0, 0.30, 0.35, 25),
        ([("hdr_cleaner", "HeaderSanitizer")],
         ["strip_header_crlf", "sanitize_header_val"],
         WEB_LANGS, [1, 2], 0.0, 0.0, 0.0, 0.0, 0.05, 25),
        # Coherent safe deser / JSON / YAML safe_load / primitive parsers / XML & LDAP & XPath sanitizers
        ([("cfg_yaml", "SafeYaml")],
         ["safe_load_config", "safe_load_yaml"],
         WEB_LANGS, [1, 2], 0.0, 0.0, 0.0, 0.0, 0.0, 20),
        ([("json_codec", "JsonParser"), ("toml_cfg", "TomlParser")],
         ["parse_json_object", "load_toml_config"],
         SYS_LANGS, [1, 2], 0.0, 0.0, 0.0, 0.0, 0.0, 25),
        ([("num_parser", "NumberParser"), ("xml_guard", "XmlSecurity"), ("dir_escaper", "LdapEscaper")],
         ["parse_int64", "parse_uuid_str", "disable_external_entities", "escape_ldap_filter", "escape_xpath_literal"],
         SYS_LANGS, [1, 2], 0.0, 0.0, 0.0, 0.0, 0.05, 35),
        # Coherent collections, cache, metrics, math, date
        ([("lru_cache", "CacheMap"), ("order_map", "HashMap")],
         ["get_cached_entry", "lookup_by_key", "contains_entry", "clear_cache"],
         SYS_LANGS, [0, 1, 2], 0.0, 0.0, 0.0, 0.0, 0.20, 30),
        ([("metric_sink", "MetricsClient"), ("math_lib", "MathOps"), ("date_fmt", "DateFormatter"), ("input_checker", "Validator")],
         ["increment_counter", "clamp_number", "format_iso_date", "is_valid_email"],
         SYS_LANGS, [0, 1, 2], 0.0, 0.0, 0.0, 0.0, 0.20, 30),
    ]
    for recvs, cals, langs, acs, p_sql, p_html, p_bash, p_url, p_cond, cnt in val_hn_groups:
        val += _sample_examples(
            rng, CLS_NONE, cnt, recvs, cals, langs, acs,
            p_sql=p_sql, p_html=p_html, p_bash=p_bash, p_url=p_url, p_cond=p_cond,
            p_empty_recv=0.04, is_hard_negative=True,
        )

    # Completely unseen neutral domain words (ZERO overlap with biz_nouns_train!)
    unseen_biz_nouns = [
        "maritime", "vessel", "harbor", "orchard", "harvest", "vineyard", "stadium",
        "turnstile", "foundry", "kiln", "observatory", "telescope", "bakery", "pastry",
        "aquarium", "reef", "brewery", "cellar", "museum", "gallery", "symphony",
        "orchestra", "glacier", "canyon", "meadow", "lantern", "beacon",
        "tapestry", "ceramic", "porcelain", "mosaic", "pendulum", "turbine", "dynamo",
    ]
    unseen_biz_verbs = [
        "dock", "anchor", "prune", "ferment", "polish", "forge", "anneal",
        "curate", "tune", "survey", "tally", "weigh", "catalog",
        "rehearse", "compose", "braid", "glaze", "sculpt", "check_status",
        "count_slots", "compute_yield", "estimate_draft", "record_reading",
    ]
    for _ in range(180):
        lang = rng.choice(SYS_LANGS)
        rn = rng.choice(unseen_biz_nouns)
        rec_raw = f"{rn}_ops" if rng.random() < 0.7 else rn
        rec_type = _maybe_type(_to_pascal(rec_raw), lang, rng)
        cv = rng.choice(unseen_biz_verbs)
        cn = rng.choice(unseen_biz_nouns)
        callee = _style_for_lang(f"{cv}_{cn}", lang, rng)
        val.append(
            CallsiteExample(
                callee_name=callee,
                receiver_raw="" if rng.random() < 0.05 else rec_raw,
                receiver_type="" if not rec_raw else rec_type,
                arg_count=rng.choice([0, 1, 2, 3]),
                lang=lang,
                is_in_condition=rng.random() < 0.15,
                label=CLS_NONE,
                is_hard_negative=False,
                is_random_neutral=True,
            )
        )

    train_keys = {
        (e.callee_name.lower(), e.receiver_raw.lower(), e.receiver_type.lower())
        for e in train
    }
    val_disjoint = [
        e for e in val
        if (e.callee_name.lower(), e.receiver_raw.lower(), e.receiver_type.lower()) not in train_keys
    ]

    rng.shuffle(train)
    rng.shuffle(val_disjoint)
    return train, val_disjoint


# =============================================================================
# 512 -> 32 (ReLU) -> 16 MLP Training (NumPy float64 + Pure-Python fallback)
# =============================================================================

def train_mlp_numpy(
    train_feats: List[List[int]],
    train_labels: List[int],
    train_is_hn: List[bool],
    seed: int = 42,
    epochs: int = 100,
    batch_size: int = 64,
    lr_max: float = 0.011,
    lr_min: float = 0.0003,
    weight_decay: float = 8.0e-3,
    l1_w1: float = 3.5e-4,
    feat_dropout: float = 0.18,
    noise_bits_pos: int = 2,
    noise_bits_none: int = 2,
    w1_clip: float = 0.72,
    w2_clip: float = 1.60,
    hn_weight: float = 2.8,
    none_weight: float = 2.0,
    focal_fp_gain: float = 6.5,
    label_smooth: float = 0.01,
) -> Tuple["np.ndarray", "np.ndarray", "np.ndarray", "np.ndarray"]:
    """
    Trains 512 -> 32 (ReLU) -> 16 MLP using ONLY training data (carving out an
    internal 10% dev split for checkpoint selection so held-out OOD validation
    remains 100% untouched). Uses focal hard-negative reweighting to drive
    false-positive rate on NONE < 1% while preserving high positive recall.
    """
    rng = np.random.default_rng(seed)
    n_total = len(train_feats)

    X_full = np.zeros((n_total, INPUT_DIM), dtype=np.float64)
    for i, f_list in enumerate(train_feats):
        X_full[i, f_list] = 1.0
    y_full = np.array(train_labels, dtype=np.int64)

    sw_full = np.ones(n_total, dtype=np.float64)
    for i, (lbl, is_hn) in enumerate(zip(train_labels, train_is_hn)):
        if lbl == CLS_NONE:
            sw_full[i] = hn_weight if is_hn else none_weight

    # Carve internal 10% dev split (strictly from train_ex)
    n_dev = max(int(n_total * 0.10), 200)
    dev_idx = np.arange(n_dev)
    tr_idx = np.arange(n_dev, n_total)

    X_dev, y_dev = X_full[dev_idx], y_full[dev_idx]
    X_tr, y_tr, sw_tr = X_full[tr_idx], y_full[tr_idx], sw_full[tr_idx]

    # Synthetic random-bucket background NONE samples calibrate all 512 buckets
    # against random 3-gram hash collisions from unseen business identifiers.
    n_bg = 2400
    X_bg = np.zeros((n_bg, INPUT_DIM), dtype=np.float64)
    for i in range(n_bg):
        k = int(rng.integers(10, 30))
        cols = rng.choice(INPUT_DIM, size=k, replace=False)
        X_bg[i, cols] = 1.0
    y_bg = np.full(n_bg, CLS_NONE, dtype=np.int64)
    w_bg = np.full(n_bg, 1.8, dtype=np.float64)

    # Also evaluate dev on 300 unseen synthetic random-bucket probes
    X_dev_bg = np.zeros((300, INPUT_DIM), dtype=np.float64)
    for i in range(300):
        k = int(rng.integers(10, 30))
        cols = rng.choice(INPUT_DIM, size=k, replace=False)
        X_dev_bg[i, cols] = 1.0
    X_dev_all = np.vstack([X_dev, X_dev_bg])
    y_dev_all = np.concatenate([y_dev, np.full(300, CLS_NONE, dtype=np.int64)])

    X_all = np.vstack([X_tr, X_bg])
    y_all = np.concatenate([y_tr, y_bg])
    w_all = np.concatenate([sw_tr, w_bg])
    n_all = len(y_all)

    W1 = rng.standard_normal((INPUT_DIM, HIDDEN_DIM)) * 0.12
    b1 = np.zeros(HIDDEN_DIM, dtype=np.float64)
    W2 = rng.standard_normal((NUM_CLASSES, HIDDEN_DIM)) * 0.18
    b2 = np.zeros(NUM_CLASSES, dtype=np.float64)
    b2[CLS_NONE] = 1.0

    params = [W1, b1, W2, b2]
    m_state = [np.zeros_like(p) for p in params]
    v_state = [np.zeros_like(p) for p in params]
    beta1, beta2, eps = 0.9, 0.999, 1e-8
    step = 0

    best_score = -1e9
    best_weights = tuple(p.copy() for p in params)

    # Note: np.errstate suppresses spurious macOS Accelerate BLAS FP-flag warnings;
    # we explicitly assert np.isfinite() after training.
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

                if feat_dropout > 0.0:
                    mask = (rng.random(xb.shape) >= feat_dropout).astype(np.float64)
                    xb *= mask
                if noise_bits_pos > 0:
                    pos_rows = np.where(yb != CLS_NONE)[0]
                    if len(pos_rows) > 0:
                        noise_cols = rng.integers(0, INPUT_DIM, size=(len(pos_rows), noise_bits_pos))
                        xb[pos_rows[:, None], noise_cols] = 1.0
                if noise_bits_none > 0:
                    neg_rows = np.where(yb == CLS_NONE)[0]
                    if len(neg_rows) > 0:
                        noise_cols = rng.integers(0, INPUT_DIM, size=(len(neg_rows), noise_bits_none))
                        xb[neg_rows[:, None], noise_cols] = 1.0

                z1 = xb @ W1 + b1
                h1 = np.maximum(z1, 0.0)
                logits = h1 @ W2.T + b2

                logits_shift = logits - np.max(logits, axis=1, keepdims=True)
                exp_l = np.exp(logits_shift)
                probs = exp_l / np.sum(exp_l, axis=1, keepdims=True)

                # Focal FP amplification on NONE samples leaking probability mass to classes 1..15
                none_rows = yb == CLS_NONE
                if focal_fp_gain > 0.0 and np.any(none_rows):
                    p_leak = 1.0 - probs[none_rows, CLS_NONE]
                    wb[none_rows] *= 1.0 + focal_fp_gain * p_leak

                target = np.full((bs, NUM_CLASSES), label_smooth / NUM_CLASSES, dtype=np.float64)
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
                        p *= (1.0 - lr * weight_decay)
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
                none_mask = y_dev_all == CLS_NONE
                none_fp = float(np.mean(dev_preds[none_mask] != CLS_NONE))
                score = dev_acc - 3.5 * none_fp
                if score > best_score:
                    best_score = score
                    best_weights = tuple(p.copy() for p in params)

    for arr in best_weights:
        assert np.all(np.isfinite(arr)), "Non-finite weight detected after training"
    return best_weights  # type: ignore


def train_mlp_pure_python(
    train_feats: List[List[int]],
    train_labels: List[int],
    train_is_hn: List[bool],
    seed: int = 42,
    epochs: int = 25,
    lr: float = 0.02,
    weight_decay: float = 2e-3,
) -> Tuple[List[List[float]], List[float], List[List[float]], List[float]]:
    """Zero-dependency pure-Python SGD trainer fallback."""
    rng = random.Random(seed)
    W1 = [[rng.gauss(0.0, 0.08) for _ in range(HIDDEN_DIM)] for _ in range(INPUT_DIM)]
    b1 = [0.0] * HIDDEN_DIM
    W2 = [[rng.gauss(0.0, 0.12) for _ in range(HIDDEN_DIM)] for _ in range(NUM_CLASSES)]
    b2 = [0.0] * NUM_CLASSES
    b2[CLS_NONE] = 0.6

    order = list(range(len(train_feats)))
    for ep in range(epochs):
        rng.shuffle(order)
        cur_lr = lr * (0.5 * (1.0 + math.cos(math.pi * ep / max(epochs - 1, 1))))
        for idx in order:
            feats = train_feats[idx]
            y = train_labels[idx]
            w = 2.2 if (y == CLS_NONE and train_is_hn[idx]) else (1.5 if y == CLS_NONE else 1.0)

            z1 = list(b1)
            for f in feats:
                row = W1[f]
                for h in range(HIDDEN_DIM):
                    z1[h] += row[h]
            h1 = [v if v > 0.0 else 0.0 for v in z1]

            logits = [0.0] * NUM_CLASSES
            for c in range(NUM_CLASSES):
                row = W2[c]
                s = b2[c]
                for h in range(HIDDEN_DIM):
                    s += row[h] * h1[h]
                logits[c] = s

            m = max(logits)
            exps = [math.exp(v - m) for v in logits]
            inv_sum = 1.0 / sum(exps)
            probs = [e * inv_sum for e in exps]

            d_logits = [(probs[c] - (1.0 if c == y else 0.0)) * w for c in range(NUM_CLASSES)]
            dh1 = [0.0] * HIDDEN_DIM
            for c in range(NUM_CLASSES):
                dl = d_logits[c]
                row = W2[c]
                b2[c] -= cur_lr * dl
                for h in range(HIDDEN_DIM):
                    dh1[h] += dl * row[h]
                    row[h] -= cur_lr * (dl * h1[h] + weight_decay * row[h])

            for h in range(HIDDEN_DIM):
                if z1[h] > 0.0:
                    dz = dh1[h]
                    b1[h] -= cur_lr * dz
                    for f in feats:
                        W1[f][h] -= cur_lr * (dz + weight_decay * W1[f][h])

    return W1, b1, W2, b2


# =============================================================================
# INT8 Quantization & Evaluation
# =============================================================================

def quantize_model(
    W1_f,
    b1_f,
    W2_f,
    b2_f,
    calib_feats: List[List[int]],
    calib_labels: List[int],
    seed: int = 42,
) -> Tuple[List[int], List[int], List[int], List[int], int]:
    """
    Symmetric per-tensor INT8 quantization of W1 & W2 with INT32 biases b1 & b2.
    Uses ONLY the internal training-carved calibration split (+ synthetic random
    hash probes) to pick optimal `shift1` in (4, 5, 3) and calibrate `b2[0]` so
    held-out OOD validation remains 100% untouched!
    """
    rng = random.Random(seed ^ 0x5A5A)
    synth_none_feats = [sorted(rng.sample(range(INPUT_DIM), rng.randint(12, 28))) for _ in range(400)]
    all_feats = list(calib_feats) + synth_none_feats
    all_labels = list(calib_labels) + [CLS_NONE] * len(synth_none_feats)

    if HAS_NUMPY:
        w1_arr = np.asarray(W1_f, dtype=np.float64)
        b1_arr = np.asarray(b1_f, dtype=np.float64)
        w2_arr = np.asarray(W2_f, dtype=np.float64)
        b2_arr = np.asarray(b2_f, dtype=np.float64)
        max_w1 = float(np.max(np.abs(w1_arr)))
        max_w2 = float(np.max(np.abs(w2_arr)))
        scale_w1 = max(max_w1 / 127.0, 1e-8)
        scale_w2 = max(max_w2 / 127.0, 1e-8)
        w1_q = np.clip(np.rint(w1_arr / scale_w1), -127, 127).astype(np.int32).reshape(-1).tolist()
        b1_q = np.rint(b1_arr / scale_w1).astype(np.int32).tolist()
        w2_q = np.clip(np.rint(w2_arr / scale_w2), -127, 127).astype(np.int32).reshape(-1).tolist()
    else:
        max_w1 = max(abs(v) for row in W1_f for v in row)
        max_w2 = max(abs(v) for row in W2_f for v in row)
        scale_w1 = max(max_w1 / 127.0, 1e-8)
        scale_w2 = max(max_w2 / 127.0, 1e-8)
        w1_q = [max(-127, min(127, int(round(v / scale_w1)))) for row in W1_f for v in row]
        b1_q = [int(round(v / scale_w1)) for v in b1_f]
        w2_q = [max(-127, min(127, int(round(v / scale_w2)))) for row in W2_f for v in row]

    best_candidate = None
    best_rank = (-1.0, -1e9, -1e9)

    for shift1 in (4, 5, 3):
        scale_h = scale_w1 * float(1 << shift1)
        scale_b2 = scale_h * scale_w2
        if HAS_NUMPY:
            b2_base = np.rint(b2_arr / scale_b2).astype(np.int32).tolist()
        else:
            b2_base = [int(round(v / scale_b2)) for v in b2_f]

        # Precompute logits once per shift1
        cached_logits = []
        max_hq_seen = 0
        saturated = 0
        for feats in all_feats:
            logits, max_hq = infer_int8_scalar(w1_q, b1_q, w2_q, b2_base, shift1, feats)
            cached_logits.append(logits)
            if max_hq > max_hq_seen:
                max_hq_seen = max_hq
            if max_hq >= 127:
                saturated += 1

        # Calibrate b2[0] delta on calibration split to enforce ultra-low NONE FPR
        # without hurting positive recall.
        unit = max(int(round(0.25 / max(scale_b2, 1e-9))), 1)
        for mult in range(0, 18):
            delta0 = mult * unit
            correct = 0
            none_total = 0
            none_fp = 0
            for logits, lbl in zip(cached_logits, all_labels):
                best_c = 0
                best_v = logits[0] + delta0
                for c in range(1, NUM_CLASSES):
                    if logits[c] > best_v:
                        best_v = logits[c]
                        best_c = c
                if best_c == lbl:
                    correct += 1
                if lbl == CLS_NONE:
                    none_total += 1
                    if best_c != CLS_NONE:
                        none_fp += 1

            acc = correct / max(len(all_labels), 1)
            fpr = none_fp / max(none_total, 1)
            no_sat = 1.0 if (saturated == 0 and max_hq_seen <= 116) else (0.5 if saturated == 0 else 0.0)
            # Strongly prefer zero saturation headroom & <=0.2% calibration FPR, then maximize accuracy
            low_fpr = 1.0 if fpr <= 0.002 else 0.0
            rank = (no_sat + low_fpr, acc - 5.0 * fpr, -abs(max_hq_seen - 90))
            if rank > best_rank:
                best_rank = rank
                b2_q = list(b2_base)
                # Add +1 unit safety cushion toward NONE for unseen OOD hash collisions
                b2_q[CLS_NONE] += delta0 + unit
                best_candidate = (w1_q, b1_q, w2_q, b2_q, shift1)

    assert best_candidate is not None
    return best_candidate


def evaluate_int8(
    w1: Sequence[int],
    b1: Sequence[int],
    w2: Sequence[int],
    b2: Sequence[int],
    shift1: int,
    examples: Sequence[CallsiteExample],
    feats_list: Sequence[List[int]],
) -> Dict[str, object]:
    tp = Counter()
    fp = Counter()
    fn = Counter()
    confusions = Counter()

    correct = 0
    hn_total = 0
    hn_fp = 0
    rn_total = 0
    rn_fp = 0
    none_total = 0
    none_fp = 0
    max_hq_all = 0
    margins_pos: List[int] = []
    margins_none: List[int] = []

    for ex, feats in zip(examples, feats_list):
        logits, max_hq = infer_int8_scalar(w1, b1, w2, b2, shift1, feats)
        if max_hq > max_hq_all:
            max_hq_all = max_hq
        sorted_c = sorted(range(NUM_CLASSES), key=lambda c: logits[c], reverse=True)
        pred = sorted_c[0]
        margin = logits[sorted_c[0]] - logits[sorted_c[1]]

        if pred == ex.label:
            correct += 1
            tp[ex.label] += 1
            if ex.label == CLS_NONE:
                margins_none.append(margin)
            else:
                margins_pos.append(margin)
        else:
            fp[pred] += 1
            fn[ex.label] += 1
            confusions[(ex.label, pred)] += 1

        if ex.label == CLS_NONE:
            none_total += 1
            if pred != CLS_NONE:
                none_fp += 1
            if ex.is_hard_negative:
                hn_total += 1
                if pred != CLS_NONE:
                    hn_fp += 1
            if ex.is_random_neutral:
                rn_total += 1
                if pred != CLS_NONE:
                    rn_fp += 1

    per_class = []
    f1s = []
    for c in range(NUM_CLASSES):
        p = tp[c] / (tp[c] + fp[c]) if (tp[c] + fp[c]) > 0 else 1.0
        r = tp[c] / (tp[c] + fn[c]) if (tp[c] + fn[c]) > 0 else 1.0
        f1 = (2 * p * r / (p + r)) if (p + r) > 0 else 0.0
        f1s.append(f1)
        per_class.append((c, CLASS_NAMES[c], tp[c] + fn[c], p, r, f1))

    return {
        "accuracy": correct / max(len(examples), 1),
        "macro_f1": sum(f1s) / NUM_CLASSES,
        "none_fpr": none_fp / max(none_total, 1),
        "none_fp": none_fp,
        "none_total": none_total,
        "hn_fpr": hn_fp / max(hn_total, 1),
        "hn_fp": hn_fp,
        "hn_total": hn_total,
        "rn_fpr": rn_fp / max(rn_total, 1),
        "rn_fp": rn_fp,
        "rn_total": rn_total,
        "max_hq": max_hq_all,
        "avg_margin_pos": sum(margins_pos) / max(len(margins_pos), 1),
        "avg_margin_none": sum(margins_none) / max(len(margins_none), 1),
        "per_class": per_class,
        "top_confusions": confusions.most_common(10),
    }


def run_smoke_probes(
    w1: Sequence[int],
    b1: Sequence[int],
    w2: Sequence[int],
    b2: Sequence[int],
    shift1: int,
) -> List[Tuple[str, str, str, int, bool]]:
    probes = [
        ("db.exec_raw_sql", CallsiteExample("exec_raw_sql", "db", "Database", 1, "python", has_sql_tpl=True), CLS_SINK_SQLI),
        ("proc.spawn_cmd", CallsiteExample("spawn_cmd", "proc", "Process", 1, "python", has_bash_tpl=True), CLS_SINK_CMDI),
        ("tmpl.render_html", CallsiteExample("render_html", "tmpl", "Template", 1, "javascript", has_html_tpl=True), CLS_SINK_XSS),
        ("fs.open_file", CallsiteExample("open_file", "fs", "FileSystem", 1, "rust"), CLS_SINK_PATH),
        ("http.fetch_url", CallsiteExample("fetch_url", "http", "HttpClient", 1, "go", has_url_arg=True), CLS_SINK_SSRF),
        ("xml.parse_doc", CallsiteExample("parse_doc", "xml", "XmlParser", 1, "java"), CLS_SINK_XXE),
        ("yaml.load_obj", CallsiteExample("load_obj", "yaml", "Yaml", 1, "python"), CLS_SINK_DESER),
        ("ldap.search_filter", CallsiteExample("search_filter", "ldap", "LdapClient", 2, "java"), CLS_SINK_LDAPI),
        ("xpath.eval_expr", CallsiteExample("eval_expr", "xpath", "XPath", 2, "java"), CLS_SINK_XPATHI),
        ("vm.eval_code", CallsiteExample("eval_code", "vm", "VmModule", 1, "javascript"), CLS_SINK_CODEI),
        ("resp.send_redirect", CallsiteExample("send_redirect", "resp", "HttpResponse", 1, "java", has_url_arg=True), CLS_SINK_REDIRECT),
        ("resp.set_header", CallsiteExample("set_header", "resp", "HttpResponse", 2, "go"), CLS_SINK_HEADER_LOG),
        ("req.get_param", CallsiteExample("get_param", "req", "HttpRequest", 1, "python"), CLS_SOURCE_HTTP),
        ("env.read_var", CallsiteExample("read_env_var", "env", "Environment", 1, "rust"), CLS_SOURCE_ENV_FILE),
        ("str.trim_lower", CallsiteExample("trim_lower", "str", "String", 0, "python"), CLS_PROPAGATOR),
        # Hard negatives -> MUST be NONE
        ("db.prepare_statement", CallsiteExample("prepare_statement", "db", "Database", 1, "java", has_sql_tpl=True), CLS_NONE),
        ("sql.bind_param", CallsiteExample("bind_param", "sql", "PreparedStatement", 2, "php"), CLS_NONE),
        ("html.escape_text", CallsiteExample("escape_html", "html", "HtmlEscaper", 1, "python", has_html_tpl=True), CLS_NONE),
        ("path.basename", CallsiteExample("basename", "path", "Path", 1, "python"), CLS_NONE),
        ("url.validate_host", CallsiteExample("validate_host", "url", "UrlValidator", 1, "go", has_url_arg=True, is_in_condition=True), CLS_NONE),
        ("yaml.safe_load", CallsiteExample("safe_load", "yaml", "Yaml", 1, "python"), CLS_NONE),
        ("json.loads", CallsiteExample("loads", "json", "Json", 1, "python"), CLS_NONE),
        ("list.get", CallsiteExample("get", "list", "ArrayList", 1, "java"), CLS_NONE),
        ("map.get", CallsiteExample("get", "map", "HashMap", 1, "java"), CLS_NONE),
        ("set.contains", CallsiteExample("contains", "set", "HashSet", 1, "rust", is_in_condition=True), CLS_NONE),
        ("math.max", CallsiteExample("max", "math", "Math", 2, "javascript"), CLS_NONE),
        ("date.format", CallsiteExample("format", "date", "DateTime", 1, "java"), CLS_NONE),
        ("metrics.increment", CallsiteExample("increment", "metrics", "Metrics", 1, "go"), CLS_NONE),
        ("cache.clear", CallsiteExample("clear", "cache", "LruCache", 0, "rust"), CLS_NONE),
        ("log.debug", CallsiteExample("debug", "log", "Logger", 1, "python"), CLS_NONE),
        ("vec.len", CallsiteExample("len", "vec", "Vec", 0, "rust"), CLS_NONE),
        ("pstmt.executeQuery()", CallsiteExample("executeQuery", "pstmt", "PreparedStatement", 0, "java"), CLS_NONE),
    ]
    results = []
    for name, ex, expected in probes:
        feats = extract_features(ex)
        logits, _ = infer_int8_scalar(w1, b1, w2, b2, shift1, feats)
        ranked = sorted(range(NUM_CLASSES), key=lambda c: logits[c], reverse=True)
        pred = ranked[0]
        margin = logits[ranked[0]] - logits[ranked[1]]
        results.append((name, CLASS_NAMES[expected], CLASS_NAMES[pred], margin, pred == expected))
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description="Train and export Maple MNET0001 INT8 API role classifier.")
    default_out = Path(__file__).resolve().parent.parent / "crates" / "maple-lower" / "models" / "api_role_v1.mnet"
    parser.add_argument("--out", type=Path, default=default_out, help="Output .mnet file path")
    parser.add_argument("--seed", type=int, default=0x4D41504C, help="Deterministic PRNG seed")
    parser.add_argument("--epochs", type=int, default=95, help="Training epochs (NumPy backend)")
    args = parser.parse_args()

    assert split_ident("getUserById") == ["get", "user", "by", "id"]
    assert split_ident("HTTPServer") == ["http", "server"]
    assert split_ident("exec_raw_sql") == ["exec", "raw", "sql"]
    assert split_ident("XMLHttpRequest") == ["xml", "http", "request"]

    print(f"[mnet] backend={'numpy ' + np.__version__ if HAS_NUMPY else 'pure-python'} seed={args.seed:#x}")
    train_ex, val_ex = build_datasets(seed=args.seed)
    train_feats = [extract_features(e) for e in train_ex]
    val_feats = [extract_features(e) for e in val_ex]
    train_labels = [e.label for e in train_ex]
    val_labels = [e.label for e in val_ex]
    train_is_hn = [e.is_hard_negative for e in train_ex]

    none_ratio = sum(1 for y in train_labels if y == CLS_NONE) / len(train_labels)
    hn_ratio = sum(1 for e in train_ex if e.is_hard_negative) / len(train_ex)
    print(
        f"[mnet] dataset: train={len(train_ex)} (NONE={none_ratio:.1%}, hard_neg={hn_ratio:.1%}), "
        f"ood_val={len(val_ex)} (strictly disjoint)"
    )

    n_dev = max(int(len(train_feats) * 0.10), 200)
    calib_feats = train_feats[:n_dev]
    calib_labels = train_labels[:n_dev]

    if HAS_NUMPY:
        W1, b1, W2, b2 = train_mlp_numpy(
            train_feats, train_labels, train_is_hn,
            seed=args.seed, epochs=args.epochs,
        )
        X_val = np.zeros((len(val_feats), INPUT_DIM), dtype=np.float64)
        for i, fl in enumerate(val_feats):
            X_val[i, fl] = 1.0
        with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
            val_logits_f = np.maximum(X_val @ W1 + b1, 0.0) @ W2.T + b2
        float_acc = float(np.mean(np.argmax(val_logits_f, axis=1) == np.array(val_labels)))
        print(f"[mnet] float64 OOD val accuracy (pre-calib): {float_acc:.2%}")
    else:
        W1, b1, W2, b2 = train_mlp_pure_python(
            train_feats, train_labels, train_is_hn, seed=args.seed
        )
        float_acc = None

    w1_q, b1_q, w2_q, b2_q, shift1 = quantize_model(
        W1, b1, W2, b2, calib_feats, calib_labels, seed=args.seed
    )

    blob = serialize_mnet(w1_q, b1_q, w2_q, b2_q, shift1)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes(blob)

    disk_blob = args.out.read_bytes()
    assert len(disk_blob) == EXPECTED_FILE_SIZE == 17_112
    assert disk_blob[:8] == b"MNET0001"
    dw1, db1, dw2, db2, dshift1 = deserialize_mnet(disk_blob)

    train_metrics = evaluate_int8(dw1, db1, dw2, db2, dshift1, train_ex, train_feats)
    val_metrics = evaluate_int8(dw1, db1, dw2, db2, dshift1, val_ex, val_feats)

    print(f"[mnet] wrote {args.out} ({len(disk_blob)} bytes, magic={disk_blob[:8].decode()}, shift1={dshift1})")
    print(f"[mnet] INT8 train accuracy : {train_metrics['accuracy']:.2%} (macro_f1={train_metrics['macro_f1']:.2%})")
    print(f"[mnet] INT8 OOD accuracy   : {val_metrics['accuracy']:.2%} (macro_f1={val_metrics['macro_f1']:.2%})")
    if float_acc is not None:
        print(f"[mnet] quant delta (f64-i8): {(float_acc - float(val_metrics['accuracy'])):+.2%}")
    print(
        f"[mnet] OOD NONE FPR (all)  : {val_metrics['none_fpr']:.2%} ({val_metrics['none_fp']}/{val_metrics['none_total']})"
    )
    print(
        f"[mnet] OOD Hard-Neg FPR    : {val_metrics['hn_fpr']:.2%} ({val_metrics['hn_fp']}/{val_metrics['hn_total']})"
    )
    print(
        f"[mnet] OOD Random-Biz FPR  : {val_metrics['rn_fpr']:.2%} ({val_metrics['rn_fp']}/{val_metrics['rn_total']})"
    )
    print(
        f"[mnet] max hidden h_q      : {val_metrics['max_hq']}/127 | "
        f"avg margin pos={val_metrics['avg_margin_pos']:.0f}, none={val_metrics['avg_margin_none']:.0f}"
    )

    print("\n[mnet] Per-class OOD metrics:")
    print(f"  {'ID':>2}  {'Class':<18} {'N':>4}  {'Prec':>7}  {'Rec':>7}  {'F1':>7}")
    for cid, cname, n, prec, rec, f1 in val_metrics["per_class"]:  # type: ignore
        print(f"  {cid:>2}  {cname:<18} {n:>4}  {prec:>7.2%}  {rec:>7.2%}  {f1:>7.2%}")

    if val_metrics["top_confusions"]:
        print("\n[mnet] Top OOD confusions (true -> pred: count):")
        for (t_c, p_c), cnt in val_metrics["top_confusions"]:  # type: ignore
            print(f"  {CLASS_NAMES[t_c]:<18} -> {CLASS_NAMES[p_c]:<18}: {cnt}")

    probes = run_smoke_probes(dw1, db1, dw2, db2, dshift1)
    probe_pass = sum(1 for *_, ok in probes if ok)
    print(f"\n[mnet] Smoke probes: {probe_pass}/{len(probes)} passed")
    for name, exp, pred, margin, ok in probes:
        if not ok:
            print(f"  [FAIL] {name:<24} expected={exp:<16} pred={pred:<16} margin={margin}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
