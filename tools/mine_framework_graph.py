#!/usr/bin/env python3
"""
Maple MNET v3 Real-Framework Structural, Call-Graph & Config Feature Miner.

Mines general-purpose, language-agnostic structural/graph/CFG/charset/contract
features and repository-level config key-value distributions from real open-source
codebases (C, Python, TypeScript/JavaScript, Go, PHP, Ruby, Rust, JSON, YAML, TOML).

Outputs two deterministic JSONL corpora for `tools/train_mnet_v3.py`:
  1. `mined_graph_functions.jsonl`: Repo-defined functions & macros with authentic
     call-graph in/out degrees, Engler return-value null-check ratios, condition/const
     argument ratios, body structural flags, charset-reduction hints, and structural
     invariant labels.
  2. `mined_config_kv.jsonl`: Repository-level config/schema `(section, key, value)`
     records enriched with per-repo per-key frequency, ALL_UPPER ratio, Shannon
     entropy mean/z-score, and uniqueness ratio.

Zero third-party dependencies (Python 3 stdlib only). Gracefully handles missing
source directories so CI environments without cloned repos continue cleanly.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import re
import sys
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

try:
    import tomllib  # Python 3.11+
except ImportError:  # pragma: no cover
    tomllib = None  # type: ignore


DEFAULT_FRAMEWORKS_DIR = Path(
    "/Users/tom/.gemini/antigravity/brain/a2895a20-1753-459b-b460-21a3931c9267/scratch/frameworks"
)

SKIP_DIRS = {
    ".git",
    "node_modules",
    "vendor",
    "dist",
    "build",
    "target",
    "__pycache__",
    ".venv",
    "venv",
    ".mypy_cache",
    ".pytest_cache",
    ".next",
    "coverage",
    "docs",
    "doc",
    "locale",
    "locales",
}

MAX_FILE_BYTES = 512_000
MAX_CONFIG_BYTES = 256_000

# =============================================================================
# Shared Feature Primitives (bit-exact with train_mnet_v3.py & maple-lower)
# =============================================================================


def split_ident(s: str) -> List[str]:
    """Splits identifiers on non-alphanumeric separators and camelCase transitions."""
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
        is_sep = not (ch.isascii() and ch.isalnum())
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


def shannon_entropy(s: str) -> float:
    if not s:
        return 0.0
    n = len(s)
    counts = Counter(s)
    ent = 0.0
    for c in counts.values():
        p = c / n
        ent -= p * math.log2(p)
    return ent


def is_all_upper_alpha_or_underscore(s: str) -> bool:
    if not s:
        return False
    has_upper = False
    for ch in s:
        if "A" <= ch <= "Z":
            has_upper = True
        elif ch == "_":
            continue
        else:
            return False
    return has_upper


def is_all_lower_alpha_or_underscore(s: str) -> bool:
    if not s:
        return False
    has_lower = False
    for ch in s:
        if "a" <= ch <= "z":
            has_lower = True
        elif ch == "_":
            continue
        else:
            return False
    return has_lower


# =============================================================================
# Part 1: Polyglot Structural & Call-Graph Miner
# =============================================================================

EXT_TO_LANG = {
    ".c": "c",
    ".h": "c",
    ".py": "python",
    ".js": "javascript",
    ".mjs": "javascript",
    ".cjs": "javascript",
    ".ts": "typescript",
    ".tsx": "typescript",
    ".go": "go",
    ".php": "php",
    ".rb": "ruby",
    ".rs": "rust",
}

# Language-agnostic structural patterns (pure PL/security primitives, zero repo hardcoding)
NORETURN_RE = re.compile(
    r"\b(?:abort|_exit|exit|panic|panic!|unreachable!|__builtin_unreachable|__builtin_trap|"
    r"assertFailed|_assert|__assert_fail|raise\s+\w*Error|raise\s+AssertionError|"
    r"throw\s+new\s+\w*(?:Error|Exception)|log\.Fatal|log\.Panic|fatalError|die)\b"
)

DIRECT_SINK_PATTERNS: List[Tuple[str, re.Pattern[str]]] = [
    (
        "SINK_SQLI",
        re.compile(
            r"\b(?:execute|executemany|executescript|raw_sql|exec_query|query_raw|"
            r"mysql_query|mysqli_query|pg_query|sqlite3_exec|PDO::query|->query\s*\(|"
            r"->exec\s*\(|db\.Exec|db\.Query|sqlx::query|find_by_sql|execute_sql)\s*\("
        ),
    ),
    (
        "SINK_CMDI",
        re.compile(
            r"\b(?:os\.system|subprocess\.(?:Popen|run|call|check_output|check_call)|"
            r"child_process\.(?:exec|execSync|spawn)|exec\.Command|Command::new|"
            r"shell_exec|passthru|proc_open|popen|execve|execvp|system)\s*\("
        ),
    ),
    (
        "SINK_PATH",
        re.compile(
            r"\b(?:fopen|open64|unlink|rmdir|rename|readFile|readFileSync|writeFile|"
            r"writeFileSync|os\.Open|os\.ReadFile|os\.WriteFile|os\.Remove|"
            r"fs::read|fs::write|File::open|file_get_contents|file_put_contents|"
            r"sendFile|send_file)\s*\("
        ),
    ),
    (
        "SINK_XSS",
        re.compile(
            r"\b(?:innerHTML|outerHTML|document\.write|dangerouslySetInnerHTML|"
            r"render_template_string|mark_safe|html_safe|res\.send|HttpResponse)\b"
        ),
    ),
    (
        "SINK_CODEI",
        re.compile(r"\b(?:eval|exec|vm\.runInContext|vm\.runInNewContext|Function|import_module)\s*\("),
    ),
    (
        "SINK_SSRF",
        re.compile(
            r"\b(?:requests\.(?:get|post|request)|urllib\.request\.urlopen|"
            r"http\.(?:Get|Post|Do)|fetch|axios\.(?:get|post)|curl_exec|reqwest::get)\s*\("
        ),
    ),
    (
        "SINK_DESER",
        re.compile(r"\b(?:pickle\.loads|pickle\.load|yaml\.load|unserialize|Marshal\.load)\s*\("),
    ),
    (
        "SINK_REDIRECT",
        re.compile(r"\b(?:res\.redirect|HttpResponseRedirect|http\.Redirect|redirect_to)\s*\("),
    ),
]

EXTERNAL_SOURCE_RE = re.compile(
    r"\b(?:request\.(?:GET|POST|args|form|headers|cookies|body|query|params|json)|"
    r"req\.(?:query|params|body|headers|cookies)|"
    r"\$_(?:GET|POST|REQUEST|COOKIE|SERVER)|"
    r"os\.environ|os\.getenv|os\.Getenv|env::var|process\.env|"
    r"c\.(?:Query|Param|PostForm|GetHeader|Cookie)|"
    r"r\.URL\.Query|r\.FormValue|r\.Header\.Get)\b"
)

LOOP_RE = re.compile(r"\b(?:for|while|loop|foreach|each)\b")
BRANCH_RE = re.compile(r"\b(?:if|else|switch|match|case|elif|elsif|unless)\b")
REGEX_REPLACE_RE = re.compile(
    r"\b(?:re\.(?:sub|compile|match|fullmatch)|preg_replace|preg_match|"
    r"strings\.Replace|regexp\.|replaceAll|\.replace\(|gsub|tr!)\b"
)
ALLOC_RET_RE = re.compile(
    r"\b(?:malloc|calloc|realloc|zmalloc|zcalloc|strdup|sdsnew|sdsdup|"
    r"Box::new|Arc::new|Vec::new|make\(|new\s+[A-Z]\w*)\b"
)

HTTP_CALLER_NAME_RE = re.compile(
    r"\b(?:handle|handler|route|router|endpoint|view|controller|servlet|"
    r"middleware|dispatch|serve_http|ServeHTTP|do_get|do_post|get_|post_|put_|delete_)\b",
    re.IGNORECASE,
)

HTTP_PARAM_RE = re.compile(
    r"\b(?:request|req|http_req|ctx|gin_ctx|servlet_req|params|query_params)\b"
)

# Charset-clearing structural indicators inside function bodies
CLEARS_ANGLE_RE = re.compile(
    r"(?:&lt;|&gt;|&amp;|html\.escape|escape_html|htmlspecialchars|strip_tags|"
    r"replace\([^)]*['\"]<['\"]|replace\([^)]*['\"]>['\"])"
)
CLEARS_SQUOTE_RE = re.compile(
    r"(?:replace\([^)]*\"'\"|replace\([^)]*\\'|quote_ident|escape_string|addslashes|real_escape)"
)
CLEARS_DQUOTE_RE = re.compile(
    r"(?:&quot;|replace\([^)]*'\"'|replace\([^)]*\\\"|htmlspecialchars)"
)
CLEARS_SHELL_RE = re.compile(
    r"(?:shlex\.quote|escapeshellarg|escapeshellcmd|shellescape|shell_escape)"
)
CLEARS_PATH_RE = re.compile(
    r"(?:basename|filepath\.Clean|path\.Clean|secure_filename|safe_join|replace\([^)]*'\.\.')"
)
CLEARS_CRLF_RE = re.compile(
    r"(?:replace\([^)]*['\"]\\r|replace\([^)]*['\"]\\n|strip_crlf|splitlines|\[\\r\\n\])"
)
CLEARS_NON_ALNUM_RE = re.compile(
    r"(?:\[\^a-zA-Z0-9|\[\^0-9A-Za-z|\[\^\\w\]|isalnum|isdigit|is_ascii_alphanumeric|atoi|strtol|parse::<i|strconv\.Atoi|int\()"
)

# Function / macro definition extractors per language
C_MACRO_DEF_RE = re.compile(
    r"^[ \t]*#[ \t]*define[ \t]+([A-Za-z_][A-Za-z0-9_]*)\(([^)]*)\)[ \t]*(.*)$"
)
C_FUNC_DEF_RE = re.compile(
    r"^(?:static\s+|inline\s+|extern\s+|const\s+|unsigned\s+|struct\s+)*"
    r"([A-Za-z_][A-Za-z0-9_*\s]{1,40}?)\s+([A-Za-z_][A-Za-z0-9_]{2,})\s*\(([^;{}]{0,200})\)\s*(\{?)\s*$"
)
PY_DEF_RE = re.compile(
    r"^([ \t]*)(?:async\s+)?def\s+([A-Za-z_][A-Za-z0-9_]{1,})\s*\(([^)]*)\)\s*(?:->\s*([^:]+))?:"
)
JS_TS_DEF_RE = re.compile(
    r"^(?:[ \t]*)(?:export\s+)?(?:default\s+)?(?:async\s+)?(?:function\s+([A-Za-z_$][A-Za-z0-9_$]{1,})|"
    r"(?:public\s+|private\s+|protected\s+|static\s+|readonly\s+)*([A-Za-z_$][A-Za-z0-9_$]{2,}))\s*\(([^)]*)\)\s*(?::\s*([^{]+))?\{"
)
GO_DEF_RE = re.compile(
    r"^func\s+(?:\(([^)]+)\)\s+)?([A-Za-z_][A-Za-z0-9_]{1,})\s*\(([^)]*)\)\s*([^{]*)\{"
)
PHP_DEF_RE = re.compile(
    r"^[ \t]*(?:public|protected|private|static|final|abstract|\s)*function\s+([A-Za-z_][A-Za-z0-9_]{1,})\s*\(([^)]*)\)\s*(?::\s*([^{;]+))?(\{?)\s*$"
)
RB_DEF_RE = re.compile(
    r"^([ \t]*)def\s+(?:self\.)?([A-Za-z_][A-Za-z0-9_!?]{1,})(?:\s*\(([^)]*)\))?"
)
RS_DEF_RE = re.compile(
    r"^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]{1,})(?:<[^>]*>)?\s*\(([^)]*)\)\s*(?:->\s*([^{]+))?\{"
)

CONTROL_KEYWORDS = {
    "if", "else", "for", "while", "switch", "case", "return", "sizeof", "typeof",
    "catch", "try", "finally", "new", "delete", "throw", "raise", "yield", "await",
    "match", "loop", "def", "class", "struct", "enum", "fn", "func", "function",
    "import", "from", "include", "define", "ifdef", "ifndef", "endif", "pragma",
    "true", "false", "null", "none", "nil", "void", "int", "char", "bool", "float",
    "double", "long", "short", "const", "static", "public", "private", "protected",
    "super", "this", "self", "print", "printf", "sprintf", "snprintf", "fprintf",
    "len", "range", "list", "dict", "set", "str", "int", "bool", "tuple", "type",
}

CALL_TOKEN_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_]{2,})\s*\(")
ASSIGN_CALL_RE = re.compile(
    r"(?:(?:const|let|var|auto|struct\s+\w+\s*\*?|[A-Za-z_]\w*\s*\*?)\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::=|=)\s*(?:await\s+)?(?:[A-Za-z_][\w.]*(?:\.|->|::))?([A-Za-z_][A-Za-z0-9_]{2,})\s*\("
)
COND_CALL_RE = re.compile(r"\b(?:if|while|elif|elsif|unless|assert)\b[^;\n{]*\b([A-Za-z_][A-Za-z0-9_]{2,})\s*\(")
NULL_CMP_ARG_RE = re.compile(
    r"(?:!=\s*(?:NULL|nullptr|nil|None|null|0)|==\s*(?:NULL|nullptr|nil|None|null|0)|"
    r"\bis\s+not\s+None\b|\bis\s+None\b|!\s*[A-Za-z_]\w*)"
)
CONST_LIT_RE = re.compile(
    r"^\s*(?:\"[^\"]*\"|'[^']*'|`[^`]*`|-?\d+(?:\.\d+)?|0x[0-9a-fA-F]+|true|false|True|False|NULL|None|nil|null|[A-Z][A-Z0-9_]{2,})\s*$"
)


@dataclass
class MinedFuncRecord:
    repo: str
    lang: str
    file: str
    callee_name: str
    receiver_raw: str
    receiver_type: str
    arg_count: int
    has_sql_tpl: bool
    has_html_tpl: bool
    has_bash_tpl: bool
    has_url_arg: bool
    is_in_condition: bool
    has_out_ref: bool
    # Graph & structural features (buckets 512..591)
    has_repo_graph_context: bool
    in_degree: int
    out_degree: int
    ret_used_sites: int
    null_check_ratio: float
    in_condition_ratio: float
    const_arg_ratio: float
    tainted_arg_ratio: float
    has_body: bool
    is_macro_def: bool
    body_has_noreturn_on_param_guard: bool
    body_has_direct_sink: bool
    direct_sink_class: str
    body_has_external_source: bool
    body_has_loop: bool
    body_has_branch: bool
    body_lines: int
    is_recursive: bool
    has_http_caller: bool
    has_internal_caller: bool
    is_method_on_class: bool
    returns_bool_or_void: bool
    call_has_null_cmp_arg: bool
    clears_single_quote: bool
    clears_double_quote: bool
    clears_angle_brackets: bool
    clears_shell_meta: bool
    clears_path_sep: bool
    clears_crlf: bool
    clears_non_alnum: bool
    param_to_ret_taint_preserved: bool
    param_to_ret_sanitized: bool
    param_typestate_out_set: bool
    body_has_regex_or_replace: bool
    body_has_alloc_ret: bool
    label: str


@dataclass
class _RawDef:
    name: str
    lang: str
    file: str
    receiver_raw: str
    receiver_type: str
    arg_count: int
    is_macro: bool
    is_method: bool
    returns_bool_or_void: bool
    params: List[str]
    body_lines: List[str]
    start_line: int
    end_line: int


def _extract_brace_body(lines: List[str], start_idx: int, max_lines: int = 120) -> Tuple[List[str], int]:
    depth = 0
    started = False
    out: List[str] = []
    end_idx = start_idx
    for i in range(start_idx, min(len(lines), start_idx + max_lines)):
        ln = lines[i]
        out.append(ln)
        end_idx = i
        for ch in ln:
            if ch == "{":
                depth += 1
                started = True
            elif ch == "}":
                depth -= 1
        if started and depth <= 0:
            break
    return out, end_idx


def _extract_indent_body(
    lines: List[str], start_idx: int, base_indent: int, max_lines: int = 100
) -> Tuple[List[str], int]:
    out = [lines[start_idx]]
    end_idx = start_idx
    for i in range(start_idx + 1, min(len(lines), start_idx + max_lines)):
        ln = lines[i]
        stripped = ln.strip()
        if not stripped or stripped.startswith("#"):
            out.append(ln)
            end_idx = i
            continue
        indent = len(ln) - len(ln.lstrip(" \t"))
        if indent <= base_indent:
            break
        out.append(ln)
        end_idx = i
    return out, end_idx


def _extract_ruby_body(lines: List[str], start_idx: int, base_indent: int, max_lines: int = 100) -> Tuple[List[str], int]:
    out = [lines[start_idx]]
    end_idx = start_idx
    for i in range(start_idx + 1, min(len(lines), start_idx + max_lines)):
        ln = lines[i]
        out.append(ln)
        end_idx = i
        indent = len(ln) - len(ln.lstrip(" \t"))
        if indent == base_indent and ln.strip() == "end":
            break
    return out, end_idx


def _parse_param_names(params_raw: str) -> List[str]:
    if not params_raw.strip():
        return []
    out: List[str] = []
    for part in params_raw.split(","):
        p = part.strip()
        if not p or p in ("self", "cls", "void", "...", "*args", "**kwargs"):
            continue
        # Remove default values & type annotations
        p = p.split("=")[0].strip()
        p = p.split(":")[0].strip()
        toks = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", p)
        if toks:
            name = toks[-1]
            if name not in ("self", "cls", "const", "mut", "ref", "void"):
                out.append(name)
    return out[:8]


def _extract_defs_from_file(path: Path, rel_path: str, lang: str, text: str) -> List[_RawDef]:
    lines = text.splitlines()
    defs: List[_RawDef] = []
    cur_class = ""
    i = 0
    n = len(lines)

    while i < n:
        ln = lines[i]
        stripped = ln.strip()

        # Track enclosing class/struct name lightly
        m_cls = re.match(r"^[ \t]*(?:export\s+)?(?:abstract\s+)?(?:final\s+)?(?:class|struct|impl|module)\s+([A-Za-z_][A-Za-z0-9_]*)", ln)
        if m_cls:
            cur_class = m_cls.group(1)

        if lang == "c":
            m_mac = C_MACRO_DEF_RE.match(ln)
            if m_mac:
                name, params_raw, first_body = m_mac.group(1), m_mac.group(2), m_mac.group(3)
                body = [first_body]
                j = i
                while lines[j].rstrip().endswith("\\") and j + 1 < n and len(body) < 30:
                    j += 1
                    body.append(lines[j])
                params = _parse_param_names(params_raw)
                defs.append(
                    _RawDef(
                        name=name,
                        lang=lang,
                        file=rel_path,
                        receiver_raw="",
                        receiver_type="",
                        arg_count=len(params),
                        is_macro=True,
                        is_method=False,
                        returns_bool_or_void=True,
                        params=params,
                        body_lines=body,
                        start_line=i,
                        end_line=j,
                    )
                )
                i = j + 1
                continue

            m_fn = C_FUNC_DEF_RE.match(ln)
            if m_fn:
                ret_t, name, params_raw, has_brace = (
                    m_fn.group(1).strip(),
                    m_fn.group(2),
                    m_fn.group(3),
                    bool(m_fn.group(4)),
                )
                next_is_brace = (not has_brace) and (i + 1 < n and lines[i + 1].lstrip().startswith("{"))
                if (has_brace or next_is_brace) and name not in CONTROL_KEYWORDS and not name.startswith("_"):
                    body, end_i = _extract_brace_body(lines, i)
                    params = _parse_param_names(params_raw)
                    ret_bv = any(k in ret_t.lower() for k in ("void", "bool"))
                    defs.append(
                        _RawDef(
                            name=name,
                            lang=lang,
                            file=rel_path,
                            receiver_raw="",
                            receiver_type="",
                            arg_count=len(params),
                            is_macro=False,
                            is_method=False,
                            returns_bool_or_void=ret_bv,
                            params=params,
                            body_lines=body,
                            start_line=i,
                            end_line=end_i,
                        )
                    )
                    i = end_i + 1
                    continue

        elif lang == "python":
            m_py = PY_DEF_RE.match(ln)
            if m_py:
                indent_s, name, params_raw, ret_ann = m_py.group(1), m_py.group(2), m_py.group(3), m_py.group(4) or ""
                if not (name.startswith("__") and name.endswith("__")):
                    base_indent = len(indent_s)
                    body, end_i = _extract_indent_body(lines, i, base_indent)
                    is_method = base_indent > 0 and ("self" in params_raw or "cls" in params_raw)
                    params = _parse_param_names(params_raw)
                    ret_bv = ret_ann.strip() in ("None", "bool") or all(
                        not re.search(r"\breturn\s+\S", bl) for bl in body[1:]
                    )
                    defs.append(
                        _RawDef(
                            name=name,
                            lang=lang,
                            file=rel_path,
                            receiver_raw=cur_class.lower() if is_method and cur_class else "",
                            receiver_type=cur_class if is_method else "",
                            arg_count=len(params),
                            is_macro=False,
                            is_method=is_method,
                            returns_bool_or_void=ret_bv,
                            params=params,
                            body_lines=body,
                            start_line=i,
                            end_line=end_i,
                        )
                    )
                    i = end_i + 1
                    continue

        elif lang in ("javascript", "typescript"):
            m_js = JS_TS_DEF_RE.match(ln)
            if m_js:
                name = m_js.group(1) or m_js.group(2) or ""
                params_raw = m_js.group(3) or ""
                ret_ann = (m_js.group(4) or "").strip()
                if name and name not in CONTROL_KEYWORDS and len(name) >= 3:
                    body, end_i = _extract_brace_body(lines, i)
                    is_method = m_js.group(2) is not None and bool(cur_class)
                    params = _parse_param_names(params_raw)
                    ret_bv = any(k in ret_ann.lower() for k in ("void", "boolean")) or all(
                        not re.search(r"\breturn\s+\S", bl) for bl in body[1:]
                    )
                    defs.append(
                        _RawDef(
                            name=name,
                            lang=lang,
                            file=rel_path,
                            receiver_raw=cur_class.lower() if is_method else "",
                            receiver_type=cur_class if is_method else "",
                            arg_count=len(params),
                            is_macro=False,
                            is_method=is_method,
                            returns_bool_or_void=ret_bv,
                            params=params,
                            body_lines=body,
                            start_line=i,
                            end_line=end_i,
                        )
                    )
                    i = end_i + 1
                    continue

        elif lang == "go":
            m_go = GO_DEF_RE.match(ln)
            if m_go:
                recv_raw, name, params_raw, ret_ann = m_go.group(1) or "", m_go.group(2), m_go.group(3), m_go.group(4).strip()
                if name not in CONTROL_KEYWORDS and not name.startswith("Test"):
                    body, end_i = _extract_brace_body(lines, i)
                    is_method = bool(recv_raw.strip())
                    rtype = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", recv_raw)[-1] if is_method and re.findall(r"[A-Za-z_][A-Za-z0-9_]*", recv_raw) else ""
                    params = _parse_param_names(params_raw)
                    ret_bv = ret_ann in ("", "bool")
                    defs.append(
                        _RawDef(
                            name=name,
                            lang=lang,
                            file=rel_path,
                            receiver_raw=rtype.lower() if is_method else "",
                            receiver_type=rtype if is_method else "",
                            arg_count=len(params),
                            is_macro=False,
                            is_method=is_method,
                            returns_bool_or_void=ret_bv,
                            params=params,
                            body_lines=body,
                            start_line=i,
                            end_line=end_i,
                        )
                    )
                    i = end_i + 1
                    continue

        elif lang == "php":
            m_php = PHP_DEF_RE.match(ln)
            if m_php:
                name, params_raw, ret_ann, has_brace = (
                    m_php.group(1),
                    m_php.group(2),
                    (m_php.group(3) or "").strip(),
                    bool(m_php.group(4)),
                )
                next_is_brace = (not has_brace) and (i + 1 < n and lines[i + 1].lstrip().startswith("{"))
                if (has_brace or next_is_brace) and not name.startswith("__"):
                    body, end_i = _extract_brace_body(lines, i)
                    is_method = bool(cur_class) and (len(ln) - len(ln.lstrip(" \t")) > 0)
                    params = _parse_param_names(params_raw.replace("$", ""))
                    ret_bv = ret_ann.lower() in ("void", "bool") or all(
                        not re.search(r"\breturn\s+\S", bl) for bl in body[1:]
                    )
                    defs.append(
                        _RawDef(
                            name=name,
                            lang=lang,
                            file=rel_path,
                            receiver_raw=cur_class.lower() if is_method else "",
                            receiver_type=cur_class if is_method else "",
                            arg_count=len(params),
                            is_macro=False,
                            is_method=is_method,
                            returns_bool_or_void=ret_bv,
                            params=params,
                            body_lines=body,
                            start_line=i,
                            end_line=end_i,
                        )
                    )
                    i = end_i + 1
                    continue

        elif lang == "ruby":
            m_rb = RB_DEF_RE.match(ln)
            if m_rb:
                indent_s, name, params_raw = m_rb.group(1), m_rb.group(2), m_rb.group(3) or ""
                base_indent = len(indent_s)
                body, end_i = _extract_ruby_body(lines, i, base_indent)
                is_method = bool(cur_class) and base_indent > 0
                params = _parse_param_names(params_raw)
                ret_bv = name.endswith("?")
                defs.append(
                    _RawDef(
                        name=name,
                        lang=lang,
                        file=rel_path,
                        receiver_raw=cur_class.lower() if is_method else "",
                        receiver_type=cur_class if is_method else "",
                        arg_count=len(params),
                        is_macro=False,
                        is_method=is_method,
                        returns_bool_or_void=ret_bv,
                        params=params,
                        body_lines=body,
                        start_line=i,
                        end_line=end_i,
                    )
                )
                i = end_i + 1
                continue

        elif lang == "rust":
            m_rs = RS_DEF_RE.match(ln)
            if m_rs:
                name, params_raw, ret_ann = m_rs.group(1), m_rs.group(2), (m_rs.group(3) or "").strip()
                if not name.startswith("test_"):
                    body, end_i = _extract_brace_body(lines, i)
                    is_method = "self" in params_raw
                    params = _parse_param_names(params_raw)
                    ret_bv = ret_ann in ("", "()", "bool")
                    defs.append(
                        _RawDef(
                            name=name,
                            lang=lang,
                            file=rel_path,
                            receiver_raw=cur_class.lower() if is_method and cur_class else "",
                            receiver_type=cur_class if is_method else "",
                            arg_count=len(params),
                            is_macro=False,
                            is_method=is_method,
                            returns_bool_or_void=ret_bv,
                            params=params,
                            body_lines=body,
                            start_line=i,
                            end_line=end_i,
                        )
                    )
                    i = end_i + 1
                    continue

        i += 1

    return defs


def _extract_call_args_snippet(line: str, paren_pos: int) -> str:
    depth = 0
    end = paren_pos
    for idx in range(paren_pos, len(line)):
        ch = line[idx]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                end = idx
                break
    return line[paren_pos + 1 : end] if end > paren_pos else ""


def _var_null_checked_in_window(var_name: str, window_lines: Sequence[str]) -> bool:
    if not var_name or len(var_name) < 1:
        return False
    esc = re.escape(var_name)
    pat = re.compile(
        rf"(?:\bif\s*\(\s*!?\s*{esc}\s*(?:[!=]=\s*(?:NULL|nullptr|nil|null|0|undefined)|&&|\|\||\))|"
        rf"\bif\s+{esc}\s+is\s+(?:not\s+)?None\b|"
        rf"\bif\s+not\s+{esc}\b|"
        rf"\bif\s+{esc}\s*(?:==|!=)\s*(?:nil|null|NULL|undefined)\b|"
        rf"\bunless\s+{esc}\b|"
        rf"\b{esc}\s*\?\.|"
        rf"\b(?:assert|if_let|Some\()\b[^\n]*\b{esc}\b|"
        rf"\bmatch\s+{esc}\b)"
    )
    return any(pat.search(wl) for wl in window_lines)


def mine_repo_graph(repo_dir: Path, max_files_per_repo: int = 800) -> List[MinedFuncRecord]:
    """Mines repo-level call graph, return-null contracts, and structural body features."""
    repo_name = repo_dir.name
    src_files: List[Tuple[Path, str, str]] = []
    for dp, dns, fns in os.walk(repo_dir):
        dns[:] = sorted(d for d in dns if d not in SKIP_DIRS and not d.startswith("."))
        for fn in sorted(fns):
            ext = Path(fn).suffix.lower()
            if ext not in EXT_TO_LANG:
                continue
            full = Path(dp) / fn
            rel = str(full.relative_to(repo_dir))
            # Prefer non-test implementation files for clean framework invariants
            rel_low = rel.lower()
            if any(seg in rel_low for seg in ("/tests/", "/test/", "/spec/", "__tests__", ".test.", ".spec.")):
                continue
            try:
                if full.stat().st_size > MAX_FILE_BYTES:
                    continue
            except OSError:
                continue
            src_files.append((full, rel, EXT_TO_LANG[ext]))
            if len(src_files) >= max_files_per_repo:
                break
        if len(src_files) >= max_files_per_repo:
            break

    # Pass 1: Extract all definitions in the repo
    file_texts: List[Tuple[str, str, List[str]]] = []
    defs_by_name: Dict[str, List[_RawDef]] = defaultdict(list)

    for full, rel, lang in src_files:
        try:
            text = full.read_text(encoding="utf-8", errors="ignore")
        except OSError:
            continue
        lines = text.splitlines()
        file_texts.append((rel, lang, lines))
        for d in _extract_defs_from_file(full, rel, lang, text):
            if d.name in CONTROL_KEYWORDS or len(d.name) < 3:
                continue
            defs_by_name[d.name].append(d)

    if not defs_by_name:
        return []

    # Keep canonical first definition per symbol name (prefer macro or implementation file)
    canon_defs: Dict[str, _RawDef] = {}
    for name, dlist in defs_by_name.items():
        dlist.sort(key=lambda d: (0 if d.is_macro else 1, -len(d.body_lines), d.file))
        canon_defs[name] = dlist[0]

    defined_names = set(canon_defs.keys())

    # Pass 2: Scan all call sites across the repo to build graph & deviant-behavior stats
    in_degree: Counter[str] = Counter()
    ret_used: Counter[str] = Counter()
    ret_null_checked: Counter[str] = Counter()
    in_cond_calls: Counter[str] = Counter()
    const_arg_calls: Counter[str] = Counter()
    tainted_arg_calls: Counter[str] = Counter()
    null_cmp_arg_calls: Counter[str] = Counter()
    has_http_caller: Set[str] = set()
    has_internal_caller: Set[str] = set()

    # Build quick per-file line-range -> enclosing def lookup
    defs_by_file: Dict[str, List[_RawDef]] = defaultdict(list)
    for dlist in defs_by_name.values():
        for d in dlist:
            defs_by_file[d.file].append(d)
    for dlist in defs_by_file.values():
        dlist.sort(key=lambda d: d.start_line)

    for rel, _lang, lines in file_texts:
        fdefs = defs_by_file.get(rel, [])
        fdef_idx = 0
        n_lines = len(lines)
        for li, ln in enumerate(lines):
            # Advance enclosing def cursor
            while fdef_idx < len(fdefs) and fdefs[fdef_idx].end_line < li:
                fdef_idx += 1
            enclosing: Optional[_RawDef] = None
            if fdef_idx < len(fdefs) and fdefs[fdef_idx].start_line <= li <= fdefs[fdef_idx].end_line:
                enclosing = fdefs[fdef_idx]

            # Skip definition header line itself
            if enclosing is not None and li == enclosing.start_line:
                continue

            # Check assignment-call for return-value null check mining
            m_asgn = ASSIGN_CALL_RE.search(ln)
            if m_asgn:
                lhs_var, callee = m_asgn.group(1), m_asgn.group(2)
                if callee in defined_names:
                    ret_used[callee] += 1
                    window = lines[li + 1 : min(n_lines, li + 7)]
                    if _var_null_checked_in_window(lhs_var, window):
                        ret_null_checked[callee] += 1

            # Check condition calls
            cond_matches = set(COND_CALL_RE.findall(ln))

            for m_call in CALL_TOKEN_RE.finditer(ln):
                callee = m_call.group(1)
                if callee not in defined_names:
                    continue
                if enclosing is not None and callee == enclosing.name:
                    continue  # recursion counted separately

                in_degree[callee] += 1
                if callee in cond_matches:
                    in_cond_calls[callee] += 1

                if enclosing is not None:
                    has_internal_caller.add(callee)
                    encl_hdr = enclosing.body_lines[0] if enclosing.body_lines else ""
                    if HTTP_CALLER_NAME_RE.search(enclosing.name) or HTTP_PARAM_RE.search(encl_hdr):
                        has_http_caller.add(callee)

                args_snip = _extract_call_args_snippet(ln, m_call.end() - 1)
                if args_snip:
                    if NULL_CMP_ARG_RE.search(args_snip):
                        null_cmp_arg_calls[callee] += 1
                    if HTTP_PARAM_RE.search(args_snip) or EXTERNAL_SOURCE_RE.search(args_snip):
                        tainted_arg_calls[callee] += 1
                    parts = [p.strip() for p in args_snip.split(",") if p.strip()]
                    if parts and all(CONST_LIT_RE.match(p) for p in parts):
                        const_arg_calls[callee] += 1

    # Pass 3: Analyze each canonical definition's body and emit labeled records
    records: List[MinedFuncRecord] = []
    for name, d in canon_defs.items():
        body_text = "\n".join(d.body_lines)
        body_no_hdr = "\n".join(d.body_lines[1:]) if len(d.body_lines) > 1 else body_text

        # Out-degree: distinct callees inside body
        callees_in_body = {
            c for c in CALL_TOKEN_RE.findall(body_no_hdr)
            if c not in CONTROL_KEYWORDS and c != name
        }
        out_deg = len(callees_in_body)
        is_rec = bool(re.search(rf"\b{re.escape(name)}\s*\(", body_no_hdr))

        indeg = in_degree[name]
        r_used = ret_used[name]
        nc_ratio = (ret_null_checked[name] / r_used) if r_used > 0 else 0.0
        ic_ratio = (in_cond_calls[name] / indeg) if indeg > 0 else 0.0
        ca_ratio = (const_arg_calls[name] / indeg) if indeg > 0 else 0.0
        ta_ratio = (tainted_arg_calls[name] / indeg) if indeg > 0 else 0.0
        has_null_cmp = null_cmp_arg_calls[name] > 0

        has_noreturn = bool(NORETURN_RE.search(body_text))
        has_branch = bool(BRANCH_RE.search(body_text)) or ("?" in body_text and ":" in body_text) or ("||" in body_text) or ("&&" in body_text)
        # Noreturn guard on param/condition: noreturn inside branch/ternary/macro condition
        param_in_body = (not d.params) or any(re.search(rf"\b{re.escape(p)}\b", body_text) for p in d.params)
        body_noreturn_guard = has_noreturn and has_branch and param_in_body and (len(d.body_lines) <= 25 or d.is_macro)

        direct_sink_cls = ""
        for s_cls, s_pat in DIRECT_SINK_PATTERNS:
            if s_pat.search(body_no_hdr):
                direct_sink_cls = s_cls
                break
        has_direct_sink = bool(direct_sink_cls)
        has_ext_src = bool(EXTERNAL_SOURCE_RE.search(body_no_hdr))
        has_loop = bool(LOOP_RE.search(body_no_hdr))
        has_regex_rep = bool(REGEX_REPLACE_RE.search(body_no_hdr))
        has_alloc = bool(ALLOC_RET_RE.search(body_no_hdr))

        clears_squote = bool(CLEARS_SQUOTE_RE.search(body_no_hdr))
        clears_dquote = bool(CLEARS_DQUOTE_RE.search(body_no_hdr))
        clears_angle = bool(CLEARS_ANGLE_RE.search(body_no_hdr))
        clears_shell = bool(CLEARS_SHELL_RE.search(body_no_hdr))
        clears_path = bool(CLEARS_PATH_RE.search(body_no_hdr))
        clears_crlf = bool(CLEARS_CRLF_RE.search(body_no_hdr))
        clears_non_alnum = bool(CLEARS_NON_ALNUM_RE.search(body_no_hdr))
        any_clears = (
            clears_squote or clears_dquote or clears_angle or clears_shell
            or clears_path or clears_crlf or clears_non_alnum
        )
        p2r_sanitized = any_clears and (not d.returns_bool_or_void) and (len(d.params) >= 1)
        p2r_taint = (not p2r_sanitized) and (not d.returns_bool_or_void) and (len(d.params) >= 1) and (not has_direct_sink)
        typestate_out = body_noreturn_guard and (has_null_cmp or d.is_macro)

        http_caller = name in has_http_caller
        int_caller = name in has_internal_caller

        # Purely structural/graph labeling (ZERO repo-name or identifier hardcoding!)
        label: Optional[str] = None
        if (
            body_noreturn_guard
            and (indeg >= 1 or d.is_macro)
            and not has_direct_sink
            and (d.is_macro or (d.returns_bool_or_void and r_used == 0 and len(d.body_lines) <= 18))
        ):
            label = "ASSERTION_GUARD"
        elif has_direct_sink and (has_ext_src or http_caller):
            label = direct_sink_cls
        elif has_direct_sink and (int_caller or indeg >= 1 or d.is_method) and not http_caller and not has_ext_src:
            label = "FRAMEWORK_SINK_WRAPPER"
        elif p2r_sanitized and not has_direct_sink:
            if clears_angle:
                label = "SAN_HTML"
            elif clears_squote:
                label = "SAN_SQL"
            elif clears_shell:
                label = "SAN_SHELL"
            elif clears_path:
                label = "SAN_PATH"
            elif clears_crlf:
                label = "SAN_URL"
            elif clears_non_alnum:
                label = "SAN_STRICT"
        elif r_used >= 4 and nc_ratio >= 0.70 and not has_direct_sink and not body_noreturn_guard:
            label = "NULLABLE_CONTRACT"
        elif r_used >= 4 and nc_ratio < 0.15 and not has_direct_sink and not body_noreturn_guard and not has_ext_src:
            label = "NONNULL_CONTRACT"
        elif ic_ratio >= 0.50 and d.returns_bool_or_void and not has_direct_sink and not body_noreturn_guard and indeg >= 2:
            label = "GUARD_PRED"
        elif (
            not has_direct_sink
            and not body_noreturn_guard
            and not has_ext_src
            and not any_clears
            and ic_ratio < 0.25
            and indeg >= 1
            and (r_used < 3 or (0.25 <= nc_ratio <= 0.55))
        ):
            label = "NONE"

        if label is None:
            continue

        records.append(
            MinedFuncRecord(
                repo=repo_name,
                lang=d.lang,
                file=d.file,
                callee_name=d.name,
                receiver_raw=d.receiver_raw,
                receiver_type=d.receiver_type,
                arg_count=d.arg_count,
                has_sql_tpl=(direct_sink_cls == "SINK_SQLI"),
                has_html_tpl=(direct_sink_cls == "SINK_XSS"),
                has_bash_tpl=(direct_sink_cls == "SINK_CMDI"),
                has_url_arg=(direct_sink_cls in ("SINK_SSRF", "SINK_REDIRECT")),
                is_in_condition=(ic_ratio >= 0.50),
                has_out_ref=False,
                has_repo_graph_context=True,
                in_degree=indeg,
                out_degree=out_deg,
                ret_used_sites=r_used,
                null_check_ratio=round(nc_ratio, 4),
                in_condition_ratio=round(ic_ratio, 4),
                const_arg_ratio=round(ca_ratio, 4),
                tainted_arg_ratio=round(ta_ratio, 4),
                has_body=not d.is_macro or len(d.body_lines) >= 1,
                is_macro_def=d.is_macro,
                body_has_noreturn_on_param_guard=body_noreturn_guard,
                body_has_direct_sink=has_direct_sink,
                direct_sink_class=direct_sink_cls,
                body_has_external_source=has_ext_src,
                body_has_loop=has_loop,
                body_has_branch=has_branch,
                body_lines=len(d.body_lines),
                is_recursive=is_rec,
                has_http_caller=http_caller,
                has_internal_caller=int_caller,
                is_method_on_class=d.is_method,
                returns_bool_or_void=d.returns_bool_or_void,
                call_has_null_cmp_arg=has_null_cmp,
                clears_single_quote=clears_squote,
                clears_double_quote=clears_dquote,
                clears_angle_brackets=clears_angle,
                clears_shell_meta=clears_shell,
                clears_path_sep=clears_path,
                clears_crlf=clears_crlf,
                clears_non_alnum=clears_non_alnum,
                param_to_ret_taint_preserved=p2r_taint,
                param_to_ret_sanitized=p2r_sanitized,
                param_typestate_out_set=typestate_out,
                body_has_regex_or_replace=has_regex_rep,
                body_has_alloc_ret=has_alloc,
                label=label,
            )
        )

    return records


# =============================================================================
# Part 2: Real-Framework Config / Schema Key-Value Distribution Miner
# =============================================================================

TEMPLATE_MARKER_RE = re.compile(
    r"(?:\$\{[^}]+\}|\{\{[^}]+\}\}|<[A-Z][A-Z0-9_-]{2,}>|\$[A-Z][A-Z0-9_]{2,}|"
    r"\b(?:process\.env|os\.environ|os\.getenv|ENV\[|vault:|kms:|ssm:|secretmanager:)|"
    r"\b(?:CHANGEME|REPLACE_ME|YOUR_[A-Z0-9_]+|PLACEHOLDER|EXAMPLE_[A-Z0-9_]+|"
    r"DUMMY_[A-Z0-9_]+|TODO_[A-Z0-9_]+)\b|\*{4,}|x{6,}|X{6,})",
    re.IGNORECASE,
)

PEM_HEADER_RE = re.compile(r"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----")

YAML_KV_RE = re.compile(r"^([ \t]*)([A-Za-z0-9_.-]+)\s*:\s*(.*)$")


@dataclass
class MinedConfigRecord:
    repo: str
    file: str
    section: str
    key: str
    value: str
    repo_key_freq: int
    repo_all_upper_ratio: float
    repo_mean_entropy: float
    repo_std_entropy: float
    entropy_zscore: float
    repo_unique_ratio: float
    label: str  # BENIGN_SCHEMA | HARDCODED_SECRET | PLACEHOLDER_REF


def _flatten_mapping(obj: object, section_parts: List[str], out: List[Tuple[str, str, str]]) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            ks = str(k).strip()
            if not ks or len(ks) > 80:
                continue
            if isinstance(v, str):
                vs = v.strip()
                if vs and len(vs) <= 256:
                    sec = ".".join(section_parts[-2:])
                    out.append((sec, ks, vs))
            elif isinstance(v, (dict, list)):
                _flatten_mapping(v, section_parts + [ks], out)
    elif isinstance(obj, list):
        for item in obj[:64]:
            if isinstance(item, (dict, list)):
                _flatten_mapping(item, section_parts, out)


def _parse_yaml_light(text: str) -> List[Tuple[str, str, str]]:
    out: List[Tuple[str, str, str]] = []
    stack: List[Tuple[int, str]] = []
    for raw_ln in text.splitlines()[:1500]:
        ln = raw_ln.rstrip()
        if not ln or ln.lstrip().startswith("#"):
            continue
        m = YAML_KV_RE.match(ln)
        if not m:
            continue
        indent = len(m.group(1).expandtabs(2))
        key = m.group(2).strip()
        val = m.group(3).strip()
        while stack and stack[-1][0] >= indent:
            stack.pop()
        if not val or val.startswith(("|", ">")):
            stack.append((indent, key))
            continue
        # Strip inline comments unless quoted
        if (val.startswith('"') and val.endswith('"')) or (val.startswith("'") and val.endswith("'")):
            val = val[1:-1]
        else:
            val = val.split(" #")[0].strip()
        if not val or len(val) > 256:
            continue
        sec = ".".join(k for _, k in stack[-2:])
        out.append((sec, key, val))
    return out


def mine_repo_configs(repo_dir: Path, max_files_per_repo: int = 800) -> List[MinedConfigRecord]:
    """Mines authentic repo-level config `(section, key, value)` distributions."""
    repo_name = repo_dir.name
    raw_entries: List[Tuple[str, str, str, str]] = []  # (rel_file, section, key, value)
    file_count = 0

    for dp, dns, fns in os.walk(repo_dir):
        dns[:] = sorted(d for d in dns if d not in SKIP_DIRS and d != ".git")
        for fn in sorted(fns):
            low = fn.lower()
            if not (low.endswith((".json", ".yml", ".yaml", ".toml")) or low.endswith(".env.example")):
                continue
            if "lock" in low or low in ("pnpm-lock.yaml", "package-lock.json", "yarn.lock"):
                continue
            full = Path(dp) / fn
            try:
                if full.stat().st_size > MAX_CONFIG_BYTES:
                    continue
            except OSError:
                continue
            rel = str(full.relative_to(repo_dir))
            try:
                text = full.read_text(encoding="utf-8", errors="ignore")
            except OSError:
                continue

            kvs: List[Tuple[str, str, str]] = []
            if low.endswith(".json"):
                try:
                    data = json.loads(text)
                    _flatten_mapping(data, [], kvs)
                except Exception:
                    continue
            elif low.endswith(".toml") and tomllib is not None:
                try:
                    data = tomllib.loads(text)
                    _flatten_mapping(data, [], kvs)
                except Exception:
                    continue
            elif low.endswith((".yml", ".yaml")):
                kvs = _parse_yaml_light(text)
            elif low.endswith(".env.example"):
                for ln in text.splitlines():
                    ln = ln.strip()
                    if not ln or ln.startswith("#") or "=" not in ln:
                        continue
                    k, v = ln.split("=", 1)
                    k, v = k.strip(), v.strip().strip("\"'")
                    if k and v:
                        kvs.append(("env", k, v))

            for sec, k, v in kvs:
                raw_entries.append((rel, sec, k, v))
            file_count += 1
            if file_count >= max_files_per_repo:
                break
        if file_count >= max_files_per_repo:
            break

    if not raw_entries:
        return []

    # Aggregate repo-wide per-key distributional statistics
    vals_by_key: Dict[str, List[str]] = defaultdict(list)
    for _, _, k, v in raw_entries:
        vals_by_key[k.lower()].append(v)

    stats_by_key: Dict[str, Tuple[int, float, float, float, float]] = {}
    for kl, vals in vals_by_key.items():
        freq = len(vals)
        all_up = sum(1 for v in vals if is_all_upper_alpha_or_underscore(v)) / freq
        ents = [shannon_entropy(v) for v in vals]
        mean_e = sum(ents) / freq
        var_e = sum((e - mean_e) ** 2 for e in ents) / freq
        std_e = math.sqrt(var_e)
        uniq_ratio = len(set(vals)) / freq
        stats_by_key[kl] = (freq, all_up, mean_e, std_e, uniq_ratio)

    # Deduplicate (key.lower(), value) per repo while preserving authentic repo_key_freq stats
    seen: Set[Tuple[str, str, str]] = set()
    records: List[MinedConfigRecord] = []
    for rel, sec, k, v in raw_entries:
        dkey = (sec.lower(), k.lower(), v)
        if dkey in seen:
            continue
        seen.add(dkey)

        freq, all_up, mean_e, std_e, uniq_ratio = stats_by_key[k.lower()]
        ent = shannon_entropy(v)
        zscore = (ent - mean_e) / max(std_e, 0.25)

        # Conservative structural labeling of authentic OSS configs:
        # Never accidentally label an actual committed test secret as BENIGN_SCHEMA
        if PEM_HEADER_RE.search(v):
            continue
        if TEMPLATE_MARKER_RE.search(v):
            label = "PLACEHOLDER_REF"
        else:
            # Skip rare ambiguous high-entropy values on secret-named keys so we never
            # mislabel a fixture credential as benign
            ktoks = set(split_ident(k))
            secret_words = {"secret", "password", "passwd", "apikey", "private", "credential", "passphrase"}
            has_mix = any(c.isupper() for c in v) and any(c.islower() for c in v) and any(c.isdigit() for c in v)
            if (ktoks & secret_words) and freq < 5 and len(v) >= 16 and ent >= 3.5 and (has_mix or all(c in "0123456789abcdefABCDEF" for c in v)):
                continue
            label = "BENIGN_SCHEMA"

        records.append(
            MinedConfigRecord(
                repo=repo_name,
                file=rel,
                section=sec,
                key=k,
                value=v,
                repo_key_freq=freq,
                repo_all_upper_ratio=round(all_up, 4),
                repo_mean_entropy=round(mean_e, 4),
                repo_std_entropy=round(std_e, 4),
                entropy_zscore=round(zscore, 4),
                repo_unique_ratio=round(uniq_ratio, 4),
                label=label,
            )
        )

    return records


def mine_all_frameworks(
    frameworks_dir: Path,
    max_files_per_repo: int = 800,
) -> Tuple[List[MinedFuncRecord], List[MinedConfigRecord]]:
    """Mines all subdirectories under `frameworks_dir`."""
    if not frameworks_dir.exists() or not frameworks_dir.is_dir():
        return [], []

    all_funcs: List[MinedFuncRecord] = []
    all_configs: List[MinedConfigRecord] = []

    repos = sorted(p for p in frameworks_dir.iterdir() if p.is_dir() and not p.name.startswith("."))
    for repo_dir in repos:
        funcs = mine_repo_graph(repo_dir, max_files_per_repo=max_files_per_repo)
        cfgs = mine_repo_configs(repo_dir, max_files_per_repo=max_files_per_repo)
        all_funcs.extend(funcs)
        all_configs.extend(cfgs)
        f_counts = Counter(r.label for r in funcs)
        c_counts = Counter(r.label for r in cfgs)
        print(
            f"[mine] {repo_dir.name:<10s} | funcs={len(funcs):5d} {dict(f_counts.most_common(6))} "
            f"| configs={len(cfgs):5d} {dict(c_counts)}",
            flush=True,
        )

    return all_funcs, all_configs


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Mine real-world structural/graph/contract & config features from cloned frameworks."
    )
    parser.add_argument(
        "--frameworks-dir",
        type=Path,
        default=DEFAULT_FRAMEWORKS_DIR,
        help="Root directory containing cloned open-source frameworks.",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("mined_v3"),
        help="Directory to write mined JSONL files.",
    )
    parser.add_argument(
        "--max-files-per-repo",
        type=int,
        default=800,
        help="Maximum source/config files scanned per framework repo.",
    )
    args = parser.parse_args()

    if not args.frameworks_dir.exists():
        print(
            f"[mine] frameworks dir not found ({args.frameworks_dir}); exiting cleanly with 0 records.",
            file=sys.stderr,
        )
        return 0

    funcs, cfgs = mine_all_frameworks(
        args.frameworks_dir, max_files_per_repo=args.max_files_per_repo
    )

    args.out_dir.mkdir(parents=True, exist_ok=True)
    func_path = args.out_dir / "mined_graph_functions.jsonl"
    cfg_path = args.out_dir / "mined_config_kv.jsonl"

    with func_path.open("w", encoding="utf-8") as f:
        for r in funcs:
            f.write(json.dumps(asdict(r), ensure_ascii=True) + "\n")

    with cfg_path.open("w", encoding="utf-8") as f:
        for r in cfgs:
            f.write(json.dumps(asdict(r), ensure_ascii=True) + "\n")

    print(
        f"[mine] TOTAL funcs={len(funcs)} -> {func_path} | "
        f"configs={len(cfgs)} -> {cfg_path}"
    )
    print(f"[mine] func label distribution  : {dict(Counter(r.label for r in funcs))}")
    print(f"[mine] config label distribution: {dict(Counter(r.label for r in cfgs))}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
