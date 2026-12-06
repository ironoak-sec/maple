//! Function-level Micro-IR builder (`FnBuilder`), CFG snapshots, guard/sink emission, and C/C++ memory safety helpers.

use super::*;

/// Evaluates simple constant integer expressions in C/C++ (supporting `#define` macro expansion,
/// parenthesized subexpressions, and `+`, `-`, `*`, `/`, `<<`, `>>`, unary `-`/`+`) for array
/// bounds and allocation sizes.
pub(super) fn eval_c_const_int_expr(fb: &FnBuilder<'_>, raw: &str) -> Option<i64> {
    let mut budget = 64u32;
    eval_c_const_int_expr_rec(fb, raw, 0, &mut budget)
}

fn eval_c_const_int_expr_rec(
    fb: &FnBuilder<'_>,
    raw: &str,
    depth: u32,
    budget: &mut u32,
) -> Option<i64> {
    if depth > 12 || *budget == 0 {
        return None;
    }
    *budget -= 1;
    let mut s = raw.trim();
    if s.is_empty() || s.len() > 256 || s.contains([';', '{', '}', '\n']) {
        return None;
    }
    // Strip outer balanced parentheses
    while s.starts_with('(') && s.ends_with(')') {
        let mut bal = 0i32;
        let mut wraps_all = true;
        for (i, ch) in s.char_indices() {
            match ch {
                '(' => bal += 1,
                ')' => {
                    bal -= 1;
                    if bal == 0 && i + 1 < s.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && bal == 0 {
            s = s[1..s.len() - 1].trim();
        } else {
            break;
        }
    }
    if let Some(n) = parse_int_or_bool_literal("integer", s) {
        return Some(n);
    }
    if is_simple_ident(s) {
        let norm = normalize_var_name(fb.language, s);
        if let Some(&v) = fb.var_ids.get(&norm)
            && let Some(&ci) = fb.var_const_int.get(&v)
        {
            return Some(ci);
        }
        if let Some(mac_val) = fb.file_ctx.c_obj_macros.get(s) {
            return eval_c_const_int_expr_rec(fb, mac_val, depth + 1, budget);
        }
        return None;
    }
    // Function-like 1-param macro call: `MACRO(arg)`
    if let Some(lp) = s.find('(')
        && s.ends_with(')')
        && is_simple_ident(s[..lp].trim())
    {
        let mname = s[..lp].trim();
        let arg_txt = s[lp + 1..s.len() - 1].trim();
        if let Some((param, body)) = fb.file_ctx.c_fn_macros.get(mname)
            && !arg_txt.contains(',')
        {
            let substituted = substitute_c_macro_ident(body, param, arg_txt);
            return eval_c_const_int_expr_rec(fb, &substituted, depth + 1, budget);
        }
    }

    // Split on lowest-precedence binary operators outside parentheses (right-to-left for left-assoc).
    // Never backtrack across failed operator splits: if the unique rightmost split is non-constant,
    // the entire expression is non-constant.
    for ops in [&["+", "-"][..], &["<<", ">>"][..], &["*", "/"][..]] {
        let mut bal = 0i32;
        let bytes = s.as_bytes();
        let mut i = bytes.len();
        while i > 0 {
            i -= 1;
            match bytes[i] {
                b')' => bal += 1,
                b'(' => bal -= 1,
                _ => {}
            }
            if bal != 0 || i == 0 || !s.is_char_boundary(i) {
                continue;
            }
            for &op in ops {
                let olen = op.len();
                if i + olen <= bytes.len()
                    && s.is_char_boundary(i + olen)
                    && &bytes[i..i + olen] == op.as_bytes()
                {
                    // Skip `->`, `++`, `--`, `+=`, `-=`, `*=`, `/=`
                    if olen == 1 && i + 1 < bytes.len() {
                        let next_b = bytes[i + 1];
                        if (op == "-" && (next_b == b'>' || next_b == b'-'))
                            || (op == "+" && next_b == b'+')
                            || next_b == b'='
                        {
                            continue;
                        }
                    }
                    // Skip unary sign immediately following another operator or `(`
                    let left = s[..i].trim();
                    let right = s[i + olen..].trim();
                    if left.is_empty()
                        || right.is_empty()
                        || left.ends_with([
                            '+', '-', '*', '/', '(', '<', '>', '&', '|', '^', '=', '!', '?', ':',
                            ',',
                        ])
                    {
                        continue;
                    }
                    // Avoid matching single `<`/`>` inside `<<`/`>>`
                    if olen == 1 && (op == "<" || op == ">") {
                        continue;
                    }
                    let lv = eval_c_const_int_expr_rec(fb, left, depth + 1, budget)?;
                    let rv = eval_c_const_int_expr_rec(fb, right, depth + 1, budget)?;
                    return match op {
                        "+" => lv.checked_add(rv),
                        "-" => lv.checked_sub(rv),
                        "*" => lv.checked_mul(rv),
                        "/" => (rv != 0).then(|| lv / rv),
                        "<<" => u32::try_from(rv).ok().and_then(|sh| lv.checked_shl(sh)),
                        ">>" => u32::try_from(rv).ok().and_then(|sh| lv.checked_shr(sh)),
                        _ => None,
                    };
                }
            }
        }
    }

    // Unary `+` / `-`
    if let Some(rest) = s.strip_prefix('-') {
        return eval_c_const_int_expr_rec(fb, rest, depth + 1, budget).and_then(i64::checked_neg);
    }
    if let Some(rest) = s.strip_prefix('+') {
        return eval_c_const_int_expr_rec(fb, rest, depth + 1, budget);
    }
    None
}

/// Replaces whole-identifier occurrences of `param` in `body` with `(arg)` for 1-param C macros.
pub(super) fn substitute_c_macro_ident(body: &str, param: &str, arg: &str) -> String {
    let mut out = String::with_capacity(body.len() + arg.len() * 2);
    let bytes = body.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let tok = &body[start..i];
            if tok == param {
                out.push('(');
                out.push_str(arg);
                out.push(')');
            } else {
                out.push_str(tok);
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

// -----------------------------------------------------------------------------
// Function CFG Builder (`FnBuilder`)
// -----------------------------------------------------------------------------

#[derive(Clone)]
pub(super) struct GuardSpec {
    pub(super) var_id: u16,
    pub(super) parent_var: Option<u16>,
    pub(super) clear_mask: u64,
    pub(super) charset_mask: Option<MapleCharSet128>,
    pub(super) clear_typestate: u64,
    /// When a canonicalized path-containment guard proves `cand ⊆ B` against a typed directory
    /// parameter `B`, re-emit `OP_SINK(HAZ_PATH, B)` at downstream path sinks so inter-procedural
    /// taint flowing into `B` STILL fires while `entry` taint is confined!
    pub(super) remerge_base_var: Option<u16>,
    /// True when this guard proves a Bash URL variable matches an anchored, backslash- and
    /// whitespace-free `^https?://...$` scheme regex (eliminating sticky builder side-channels).
    pub(super) bash_http_scheme_checked: bool,
    /// True ONLY when this guard's regex permits `\n` strictly via a trailing-newline end anchor
    /// (`$` without `/D` in PHP, Python `$`, or `\Z`) while the regex body itself forbids `\n`.
    pub(super) trailing_only_nl: bool,
    pub(super) on_true: bool,
}

#[derive(Clone)]
pub(super) struct FlowSnapshot {
    pub(super) var_const_str: HashMap<u16, String>,
    pub(super) var_const_int: HashMap<u16, i64>,
    pub(super) var_list_items: HashMap<u16, Vec<u16>>,
    pub(super) var_str_flags: HashMap<u16, u8>,
    pub(super) c_uninit_vars: HashSet<u16>,
    pub(super) path_confined_to_base: HashMap<u16, u16>,
    /// Unified MUST-safe per-variable typestate lattice (AND-joined across CFG merges).
    pub(super) ts_must_safe: HashMap<u16, u64>,
    /// Unified MAY-unsafe per-variable typestate lattice (OR-joined across CFG merges).
    pub(super) ts_may_unsafe: HashMap<u16, u64>,
    /// Process/file-wide MAY-unsafe configuration flags (OR-joined across CFG merges).
    pub(super) file_may_unsafe_flags: u64,
    pub(super) wrapped_buffer_target: HashMap<u16, u16>,
    pub(super) copy_alias_parent: HashMap<u16, u16>,
    pub(super) var_null_init: HashSet<u16>,
    pub(super) var_parse_proof: HashMap<u16, (u16, MapleCharSet128)>,
    pub(super) bash_url_scheme_checked: HashSet<u16>,
    pub(super) bash_url_no_at: HashSet<u16>,
    pub(super) trailing_only_nl_vars: HashSet<u16>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum EscapedDelim {
    Byte(u8),
    Symbolic(String),
}

#[derive(Clone)]
pub(super) struct LiftedLambdaInfo {
    pub(super) callee_name: String,
    pub(super) explicit_params: usize,
    pub(super) captured_names: Vec<String>,
    pub(super) escaped: bool,
    pub(super) mutated_after_escape: bool,
}

pub(super) struct FnBuilder<'s> {
    pub(super) source: &'s str,
    pub(super) file_ctx: &'s FileLowerCtx<'s>,
    pub(super) language: &'static str,
    pub(super) file_id: u32,
    pub(super) name: String,
    pub(super) qualified_name: String,
    pub(super) class_name: Option<String>,
    pub(super) fn_span: (u32, u32),
    pub(super) is_entrypoint: bool,
    pub(super) is_non_public: bool,
    pub(super) is_constructor: bool,
    pub(super) has_body: bool,
    pub(super) in_condition: bool,
    pub(super) in_sizeof_or_addr: bool,
    pub(super) decorators: Vec<String>,
    pub(super) param_names: Vec<String>,
    pub(super) param_vars: Vec<u16>,
    pub(super) factory_returns: Vec<String>,
    pub(super) local_imports: Vec<FileImport>,
    pub(super) class_field_flows: HashMap<(String, String), FieldFlow>,
    pub(super) written_class_fields: HashMap<(String, String), FieldFlow>,
    pub(super) var_source_mask: HashMap<u16, u64>,
    pub(super) var_attached_callbacks: HashMap<u16, Vec<String>>,
    pub(super) blocks: Vec<MapleBlock>,
    pub(super) block_insts: Vec<Vec<(MapleInst, (u32, u32))>>,
    pub(super) terminated: Vec<bool>,
    pub(super) cur_block: u32,
    pub(super) var_ids: HashMap<String, u16>,
    pub(super) var_types: HashMap<String, String>,
    pub(super) var_param_origin: HashMap<u16, u8>,
    pub(super) var_sanitize_mask: HashMap<u16, u64>,
    pub(super) var_const_str: HashMap<u16, String>,
    pub(super) var_const_int: HashMap<u16, i64>,
    pub(super) var_list_items: HashMap<u16, Vec<u16>>,
    pub(super) var_dict_entries: HashMap<u16, Vec<(String, u16)>>,
    pub(super) var_regex_charset: HashMap<u16, MapleCharSet128>,
    /// Compiled regex vars proven to match a finite set of constant literals (e.g. `^(asc|desc)$`).
    pub(super) var_regex_finite_enum: HashSet<u16>,
    /// Full-sequence compiled regex charsets (without requiring explicit `^...$`), strictly for
    /// implicitly full-match APIs such as ISO C++ `std::regex_match` (NEVER `std::regex_search`!).
    pub(super) var_regex_fullmatch_charset: HashMap<u16, MapleCharSet128>,
    /// Local C/C++ function pointer targets (`const char *(*_fn)(...) = c_passthrough;`).
    pub(super) var_fn_ptr_target: HashMap<String, String>,
    /// True once a C/C++ function emits `Content-Type: text/html` to `stdout`/`std::cout` (RFC 3875 CGI).
    pub(super) cgi_html_stdout: bool,
    /// Variables carrying an HTTP `Location:` or `Refresh: ... url=` CGI response header prefix.
    pub(super) cgi_redirect_header_vars: HashSet<u16>,
    /// Expression temporaries representing `std::cout` / `std::cin` / `std::stringstream` stream chains.
    pub(super) var_is_cout_stream: HashSet<u16>,
    pub(super) var_is_cin_stream: HashSet<u16>,
    pub(super) var_sstream_target: HashMap<u16, u16>,
    pub(super) cgi_redirect_stream_vars: HashSet<u16>,
    /// True when this class method returns an instance member field (`return v;` / `return this->v;`).
    pub(super) returns_receiver_field: bool,
    pub(super) var_allowlist_charset: HashMap<u16, MapleCharSet128>,
    /// Allowlist variables containing at least one empty string `""` (cannot guard URL host fallback!).
    pub(super) var_allowlist_has_empty: HashSet<u16>,
    /// Allowlist variables containing at least one numeric/bool non-string literal (reject PHP loose `in_array`!).
    pub(super) var_allowlist_has_non_str: HashSet<u16>,
    /// Exact copy-alias parent (`copy = x` -> `copy_alias_parent[copy] = x`), invalidated on ANY
    /// write/mutation to either variable!
    pub(super) copy_alias_parent: HashMap<u16, u16>,
    /// Variables proven currently `null` / `None` / `nil` / `undefined` (path-sensitive,
    /// snapshotted/joined across CFG branches and invalidated on ANY non-null write!).
    pub(super) var_null_init: HashSet<u16>,
    /// Derived-parse non-null proof (`parsed_var -> (src_var, proven_charset)`):
    /// `parsed_var` can ONLY be non-null if a strict throwing parse of `src_var` succeeded
    /// without throwing AND `src_var` has not been mutated since!
    pub(super) var_parse_proof: HashMap<u16, (u16, MapleCharSet128)>,
    /// Bash URL variables proven to match an anchored `^https?://...$` scheme regex.
    pub(super) bash_url_scheme_checked: HashSet<u16>,
    /// Bash URL authority variables proven `@`-free (no userinfo spoofing).
    pub(super) bash_url_no_at: HashSet<u16>,
    /// Bash URL authority variable -> source full URL variable (`_authority` -> `$data`).
    pub(super) bash_url_authority_from: HashMap<u16, u16>,
    /// Bash URL host variable -> `(authority_var, source_url_var)` (`_host = "${_authority%%:*}"`).
    pub(super) bash_url_host_auth: HashMap<u16, (u16, u16)>,
    /// True inside a dominating `PHP_SAPI === 'cli'` branch (suppresses `BIT_HTTP_*` while preserving `BIT_CLI_ARG`).
    pub(super) in_php_cli_branch: bool,
    /// True while lowering the RHS of a short-circuit operator (`&&`, `||`, `and`, `or`, `??`, `?:`),
    /// preventing speculative in-place narrowing of input variables by conditionally-executed validators.
    pub(super) in_conditional_rhs: bool,
    pub(super) var_map_membership: HashMap<u16, (u16, u16)>,
    pub(super) var_err_validator: HashMap<u16, (u16, Option<u16>, u64, Option<MapleCharSet128>)>,
    pub(super) module_allowlists: HashMap<String, MapleCharSet128>,
    pub(super) module_allowlist_has_empty: HashSet<String>,
    pub(super) module_regexes: HashMap<String, MapleCharSet128>,
    pub(super) pending_bash_redir_var: Option<u16>,
    pub(super) derived_from: HashMap<u16, u16>,
    pub(super) url_derived_vars: HashSet<u16>,
    /// URL host/authority component vars (`url.hostname`, `url.host`, `url.netloc`, `PHP_URL_HOST`),
    /// strictly distinct from `url_scheme_vars` (`url.scheme`, `url.protocol`, `PHP_URL_SCHEME`)!
    pub(super) url_host_vars: HashSet<u16>,
    pub(super) url_scheme_vars: HashSet<u16>,
    pub(super) path_vars: HashSet<u16>,
    /// Variables produced by a path canonicalizer (`path.resolve`, `realpath`, `filepath.Clean`,
    /// `normalize`, `getCanonicalPath`, `toRealPath`) so `..` segments are eliminated!
    pub(super) canonicalized_path_vars: HashSet<u16>,
    /// Variables produced by exact untainted stdlib/OS non-root app-sandbox directory APIs
    /// (Android `context.filesDir`/`cacheDir`, Apple `FileManager.default.urls(for: .documentDirectory, ...)`,
    /// .NET `Environment.GetFolderPath(...)`, Go `os.UserHomeDir()`/`UserConfigDir()`/`UserCacheDir()`).
    pub(super) trusted_non_root_dir_vars: HashSet<u16>,
    /// Untainted typed directory parameters (`File`/`java.io.File`/`Path`/`java.nio.file.Path`/
    /// `URL`/`Foundation.URL`/`PathBuf`/`Dir` — NEVER raw `String`!) with `var_source_mask == 0`,
    /// for relational path confinement guards (`cand.startsWith(B + sep)` / `Path.startsWith(B)`).
    pub(super) typed_dir_param_vars: HashSet<u16>,
    /// Clean non-root base directory variables that provably end with a strict directory separator
    /// (e.g., `val prefix = baseDir.canonicalPath + File.separator`, `let prefix = baseURL.path + "/"`),
    /// mapped to the optional typed directory parameter base variable they derive from.
    pub(super) trusted_base_prefix_with_sep_vars: HashMap<u16, Option<u16>>,
    /// Path-sensitive map from a relationally confined canonical path var (`cand ⊆ B`) to its
    /// typed directory parameter base var `B`, so downstream `HAZ_PATH` sinks preserve `B`'s
    /// inter-procedural taint while keeping the confined entry safe.
    pub(super) path_confined_to_base: HashMap<u16, u16>,
    /// Bitmask of `param_tag_bit(p)` for typed directory params proven as confinement bases.
    pub(super) guarded_dir_param_bits: u64,
    /// Immutable (`val` in Kotlin, `let` in Swift — NEVER `var` or `open val`) constant string,
    /// resolved type, and trusted non-root dir bindings in the current flat scope, inherited by
    /// inner methods and trailing-lambda closures when unshadowed and untainted.
    pub(super) immutable_const_strs: HashMap<String, String>,
    pub(super) immutable_var_types: HashMap<String, String>,
    pub(super) immutable_trusted_dirs: HashSet<String>,
    pub(super) immutable_trusted_prefixes: HashSet<String>,
    /// Unified MUST-safe per-variable typestate lattice (AND-joined across CFG merges).
    pub(super) ts_must_safe: HashMap<u16, u64>,
    /// Unified MAY-unsafe per-variable typestate lattice (OR-joined across CFG merges).
    pub(super) ts_may_unsafe: HashMap<u16, u64>,
    /// Process/file-wide MAY-unsafe configuration flags (OR-joined across CFG merges).
    pub(super) file_may_unsafe_flags: u64,
    /// Template environment vars -> registered template names proven HTML auto-escaped.
    pub(super) safe_named_templates: HashMap<u16, HashSet<String>>,
    /// Variables constructed via `Map.entry(k, v)` / `SimpleEntry(k, v)` storing `(key_var, val_var)`.
    pub(super) var_entry_kv: HashMap<u16, (u16, u16)>,
    /// Temporary parameter-0 static type override when lowering a Java functional-interface lambda.
    pub(super) next_lambda_param0_type: Option<String>,
    /// True inside a Ruby route handler that declared `content_type :html`.
    pub(super) ruby_html_content_type: bool,
    /// Rust `Command::new(<shell>)` builder/child process vars (e.g. `sh`/`bash`/`cmd`/`powershell`).
    pub(super) rust_shell_child_vars: HashSet<u16>,
    /// Rust `child.stdin` / `child.stdin.take()` handles belonging to a shell interpreter process.
    pub(super) rust_shell_stdin_vars: HashSet<u16>,
    /// Rust `HttpResponse` builder vars configured with an HTML `content_type("text/html...")`.
    pub(super) rust_html_response_vars: HashSet<u16>,
    /// Body-proven local Rust validator functions (`fn check(v: &str) -> Result<_, _>` whose body
    /// returns `Ok(...)` ONLY when an anchored regex `RE.is_match(v)` holds) -> proven charset.
    pub(super) rust_validator_fn_charsets: HashMap<String, MapleCharSet128>,
    /// Rust `#[derive(...Validate...)]` struct fields `(StructName, field_name)` decorated with
    /// `#[validate(custom(function = "fn_name"))]` where `fn_name` is body-proven in
    /// `rust_validator_fn_charsets` -> proven charset.
    pub(super) rust_validate_struct_fields: HashMap<(String, String), MapleCharSet128>,
    /// Tracks struct literal field bindings (`StructName { field: expr }`) -> `(StructName, [(field, val_var)])`
    /// so body-driven `.validate().is_err()` / `.validate().is_ok()` guards narrow exact field vars!
    pub(super) rust_struct_lit_bindings: HashMap<u16, (String, Vec<(String, u16)>)>,
    /// Flow-sensitive set of variables whose ONLY permitted `\n` at the current CFG program point
    /// comes strictly from a dominating trailing-newline regex end anchor (`$` without `/D`, `\Z`).
    /// Snapshotted in `FlowSnapshot` (intersected on joins) and recorded per-sink instruction!
    pub(super) trailing_only_nl_vars: HashSet<u16>,
    /// Per-sink-site `(block_idx, local_inst_idx, vars)` snapshots of `trailing_only_nl_vars`
    /// captured at `OP_SINK` / `OP_CALL_SUMMARY` / `OP_RETURN`, remapped to flat `inst_idx` in `finish()`.
    pub(super) trailing_only_nl_sinks_by_block: Vec<(u32, usize, Vec<u16>)>,
    /// Variables constructed via concatenation with a non-URL local filesystem path prefix
    /// (e.g. `'/var/app/data/' . $x`), distinguishing local file paths from unprefixed URLs.
    pub(super) local_path_prefix_vars: HashSet<u16>,
    /// PHP HTTP response variables (`response($body, ...)` / `new Response($body, ...)`) mapped
    /// to their body variable so chained `->header('Content-Type', 'text/html')` checks XSS on `$body`.
    pub(super) php_response_body_var: HashMap<u16, u16>,
    /// PHP temp/file path variables written via `file_put_contents($path, $content)` mapped to
    /// `$content`, so subsequent `include $path` / `require $path` checks Code Injection on `$content`.
    pub(super) php_file_content_var: HashMap<u16, u16>,
    /// Constant-value allowlist maps/dicts/arrays whose every entry is a clean constant literal.
    pub(super) const_value_maps: HashSet<u16>,
    /// Proven numeric scalar variables (PHP `(int)`/`(float)` casts, numeric literals, arithmetic).
    pub(super) var_numeric_scalar: HashSet<u16>,
    /// Concrete class/type name produced by invoking a dynamically resolved class reference.
    pub(super) var_resolved_type: HashMap<u16, String>,
    /// Proven non-negative upper bound `0 <= v <= ub` (e.g. C/C++ bitmask `idx & 7` -> `7`).
    pub(super) var_nonneg_upper_bound: HashMap<u16, i64>,
    /// Cumulative ASCII bytes removed/escaped via chained `.replace(...)` calls.
    pub(super) var_stripped_chars: HashMap<u16, MapleCharSet128>,
    /// Original un-stripped base variable before any chained `.replace(...)` charset narrowing,
    /// enabling exact algebraic re-basing if a later `.replace(...)` re-introduces stripped bytes
    /// or uses a dynamic replacement string.
    pub(super) var_pre_strip_var: HashMap<u16, u16>,
    /// Delimiter byte or symbolic delimiter expression (e.g. `$this->escapeChar`) escaped via
    /// doubling (`replace(D, D + D)`) or backslash-escaping on this variable.
    pub(super) var_escaped_delim: HashMap<u16, EscapedDelim>,
    /// Variable formed by prepending an opening delimiter `D` to a `D`-escaped value
    /// (`open_D + escape_D(x)`), awaiting its matching closing delimiter `close_D` to form
    /// a mathematically closed, unbreakable quoted token.
    pub(super) var_open_delim: HashMap<u16, EscapedDelim>,
    /// Non-local `http://` URL / HTTP request variables (for CWE-319 cleartext credential transport).
    pub(super) cleartext_http_vars: HashSet<u16>,
    /// Compiled regex variables with nested-quantifier / catastrophic backtracking patterns (CWE-1333).
    pub(super) redos_regex_vars: HashSet<u16>,
    pub(super) cookie_vars: HashSet<u16>,
    pub(super) maybe_null_vars: HashSet<u16>,
    pub(super) buffer_vars: HashSet<u16>,
    /// Maps a wrapper writer (e.g. `new PrintWriter(sw)`) back to its wrapped in-memory buffer (`sw`).
    pub(super) wrapped_buffer_target: HashMap<u16, u16>,
    /// Fixed-size stack arrays in C/C++ (`char buf[N]`, `int arr[N]`) — non-null by construction.
    pub(super) stack_array_vars: HashSet<u16>,
    /// Tracked constant buffer capacities `(cap_var, cap_val)` for C/C++ stack arrays and heap allocs.
    pub(super) var_buf_cap: HashMap<u16, (u16, i64)>,
    pub(super) var_buf_byte_cap: HashMap<u16, (u16, i64)>,
    /// Upper bound reached by C/C++ `for` loop induction vars (`i < M` -> `M - 1`, `i <= M` -> `M`).
    pub(super) loop_var_max_const: HashMap<u16, i64>,
    /// Lower bound reached by C/C++ descending `for` loop induction vars (`i >= 0` -> `0`).
    pub(super) loop_var_min_const: HashMap<u16, i64>,
    /// Local variables allocated via C/C++ `malloc`/`calloc`/`realloc`/`strdup`/`new` (CWE-401).
    pub(super) heap_alloc_vars: HashSet<u16>,
    /// Pointer-typed local variables in C/C++ (for CWE-761 pointer arithmetic tracking).
    pub(super) c_ptr_vars: HashSet<u16>,
    /// Unsigned integer / `size_t` variables in C/C++ (for CWE-835 and CWE-253).
    pub(super) c_unsigned_vars: HashSet<u16>,
    /// Variables assigned from pointer-returning C functions (`malloc`, `fopen`, `getenv`, etc., for CWE-253).
    pub(super) c_ptr_return_vars: HashSet<u16>,
    /// Uninitialized local C/C++ scalar/pointer variables (for CWE-457).
    pub(super) c_uninit_vars: HashSet<u16>,
    /// C/C++ variables produced by sub-object field/subscript reads (`OP_LOAD_KEY` from `p->f`, `s.f`, `a[i]`).
    /// Freeing one of these strips `PARAM_TAG_MASK` before `TS_OP_SET(TS_FREED)` so freeing a struct member
    /// catches intra-procedural UAF/double-free without poisoning the enclosing struct parameter's summary.
    pub(super) loaded_field_vars: HashSet<u16>,
    /// Locally written property keys `(obj_var, key)` so local `setProperty` shadows `.properties` files.
    pub(super) written_prop_keys: HashSet<(u16, String)>,
    /// Property objects that received at least one local `setProperty`/`set` call.
    pub(super) written_prop_objs: HashSet<u16>,
    /// Dynamic Python callee names resolved from `globals()[name]` / `getattr(mod, name)`.
    pub(super) var_dynamic_callee: HashMap<u16, String>,
    /// Constant executable path assigned to a Swift `Process` object (`proc.executableURL = ...`).
    pub(super) var_exec_bin: HashMap<u16, String>,
    /// Implicit `this` receiver variable inside Kotlin `.apply { ... }` / `.run { ... }` / `with(x) { ... }`.
    pub(super) apply_recv_var: Option<u16>,
    /// Maps an encoded/charset-narrowed variable back to its pre-encode variable so
    /// reversible decoders (`Base64.decodeBase64`, `URLDecoder.decode`, `html.unescape`)
    /// restore the exact original taint, `param_tag_bit`, and `MapleCharSet128`.
    pub(super) encoded_vars: HashMap<u16, u16>,
    /// Suppresses eager path-constructor `OP_SINK` on `File(base, user)` / `Paths.get(base, user)`
    /// when immediately chained with `.canonicalFile` / `.canonicalPath` / `.normalize()` / `.toRealPath()`.
    pub(super) suppress_eager_path_ctor_sink: bool,
    pub(super) var_str_flags: HashMap<u16, u8>,
    pub(super) var_from_call: HashMap<u16, usize>,
    pub(super) var_lambda_fn: HashMap<String, String>,
    pub(super) tmp_lambda_fn: HashMap<u16, String>,
    pub(super) lifted_lambdas: HashMap<String, LiftedLambdaInfo>,
    /// Exact single-field getter mapping on local anonymous classes (`(synth_cls, method) -> field`).
    pub(super) anon_field_getters: HashMap<(String, String), String>,
    /// Maps `(synth_cls, field_name) -> synthetic parent local var` holding constructor arg `pidx`
    /// for local PHP anonymous classes so multi-statement methods (e.g. `system($this->v)`) capture
    /// the exact constructor-field value via hybrid lambda lifting!
    pub(super) anon_ctor_field_vars: HashMap<(String, String), String>,
    /// Target return slot index (0 for primary function; `k >= 1` for Go multi-return projections).
    pub(super) return_slot_index: usize,
    /// When true (inside synthetic Go multi-return slot projections), suppress all sinks/direct findings.
    pub(super) suppress_sinks: bool,
    /// Parameter name of `resolve` inside `new Promise((resolve, ...) => { ... })`.
    pub(super) promise_resolve_param: Option<String>,
    /// Accumulated return register fed by `resolve(val)` inside a Promise executor.
    pub(super) promise_resolve_ret_var: Option<u16>,
    pub(super) config_parser_vars: HashSet<u16>,
    pub(super) charset_masks: Vec<MapleCharSet128>,
    pub(super) charset_mask_map: HashMap<MapleCharSet128, u64>,
    pub(super) break_targets: Vec<u32>,
    #[allow(clippy::vec_box)]
    pub(super) break_exit_snaps: Vec<Vec<Box<FlowSnapshot>>>,
    pub(super) continue_targets: Vec<u32>,
    pub(super) noreturn_blocks: HashSet<u32>,
    pub(super) next_var: u16,
    pub(super) call_sites: Vec<PendingCallSite>,
    pub(super) direct_findings: Vec<DirectFinding>,
    pub(super) nested_functions: Vec<LoweredFunction>,
    pub(super) call_locs: Vec<(usize, u32, usize)>,
    pub(super) speculative_sink_locs: Vec<(usize, u32, usize)>,
    pub(super) const_str_locs: Vec<(u32, usize, String)>,
}

/// Maximum valid SSA/local variable ID, capped strictly below `u16::MAX - 1` so `var_id < num_vars`
/// always holds and `u16::MAX` remains reserved as the "no receiver" sentinel.
const MAX_VAR_ID: u16 = 65_530;

impl<'s> FnBuilder<'s> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        source: &'s str,
        language: &'static str,
        file_id: u32,
        name: String,
        qualified_name: String,
        class_name: Option<String>,
        fn_span: (u32, u32),
        is_entrypoint: bool,
        decorators: Vec<String>,
        file_ctx: &'s FileLowerCtx<'s>,
    ) -> Self {
        Self {
            source,
            file_ctx,
            language,
            file_id,
            name,
            qualified_name,
            class_name,
            fn_span,
            is_entrypoint,
            is_non_public: false,
            is_constructor: false,
            has_body: true,
            in_condition: false,
            in_sizeof_or_addr: false,
            decorators,
            param_names: Vec::new(),
            param_vars: Vec::new(),
            factory_returns: Vec::new(),
            local_imports: Vec::new(),
            class_field_flows: HashMap::new(),
            written_class_fields: HashMap::new(),
            var_source_mask: HashMap::new(),
            var_attached_callbacks: HashMap::new(),
            blocks: vec![MapleBlock::default()],
            block_insts: vec![Vec::new()],
            terminated: vec![false],
            cur_block: 0,
            var_ids: HashMap::new(),
            var_types: file_ctx.module_var_types.clone(),
            var_param_origin: HashMap::new(),
            var_sanitize_mask: HashMap::new(),
            var_const_str: HashMap::new(),
            var_const_int: HashMap::new(),
            var_list_items: HashMap::new(),
            var_dict_entries: HashMap::new(),
            var_regex_charset: HashMap::new(),
            var_regex_finite_enum: HashSet::new(),
            var_regex_fullmatch_charset: HashMap::new(),
            var_fn_ptr_target: HashMap::new(),
            cgi_html_stdout: false,
            cgi_redirect_header_vars: HashSet::new(),
            var_is_cout_stream: HashSet::new(),
            var_is_cin_stream: HashSet::new(),
            var_sstream_target: HashMap::new(),
            cgi_redirect_stream_vars: HashSet::new(),
            returns_receiver_field: false,
            var_allowlist_charset: HashMap::new(),
            var_allowlist_has_empty: HashSet::new(),
            var_allowlist_has_non_str: HashSet::new(),
            copy_alias_parent: HashMap::new(),
            var_null_init: HashSet::new(),
            var_parse_proof: HashMap::new(),
            bash_url_scheme_checked: HashSet::new(),
            bash_url_no_at: HashSet::new(),
            bash_url_authority_from: HashMap::new(),
            bash_url_host_auth: HashMap::new(),
            in_php_cli_branch: false,
            in_conditional_rhs: false,
            var_map_membership: HashMap::new(),
            var_err_validator: HashMap::new(),
            module_allowlists: HashMap::new(),
            module_allowlist_has_empty: HashSet::new(),
            module_regexes: HashMap::new(),
            pending_bash_redir_var: None,
            derived_from: HashMap::new(),
            url_derived_vars: HashSet::new(),
            url_host_vars: HashSet::new(),
            url_scheme_vars: HashSet::new(),
            path_vars: HashSet::new(),
            canonicalized_path_vars: HashSet::new(),
            trusted_non_root_dir_vars: HashSet::new(),
            typed_dir_param_vars: HashSet::new(),
            trusted_base_prefix_with_sep_vars: HashMap::new(),
            path_confined_to_base: HashMap::new(),
            guarded_dir_param_bits: 0,
            immutable_const_strs: HashMap::new(),
            immutable_var_types: HashMap::new(),
            immutable_trusted_dirs: HashSet::new(),
            immutable_trusted_prefixes: HashSet::new(),
            ts_must_safe: HashMap::new(),
            ts_may_unsafe: HashMap::new(),
            file_may_unsafe_flags: 0,
            safe_named_templates: HashMap::new(),
            var_entry_kv: HashMap::new(),
            next_lambda_param0_type: None,
            ruby_html_content_type: false,
            rust_shell_child_vars: HashSet::new(),
            rust_shell_stdin_vars: HashSet::new(),
            rust_html_response_vars: HashSet::new(),
            rust_validator_fn_charsets: HashMap::new(),
            rust_validate_struct_fields: HashMap::new(),
            rust_struct_lit_bindings: HashMap::new(),
            trailing_only_nl_vars: HashSet::new(),
            trailing_only_nl_sinks_by_block: Vec::new(),
            local_path_prefix_vars: HashSet::new(),
            php_response_body_var: HashMap::new(),
            php_file_content_var: HashMap::new(),
            const_value_maps: HashSet::new(),
            var_numeric_scalar: HashSet::new(),
            var_resolved_type: HashMap::new(),
            var_nonneg_upper_bound: HashMap::new(),
            var_stripped_chars: HashMap::new(),
            var_pre_strip_var: HashMap::new(),
            var_escaped_delim: HashMap::new(),
            var_open_delim: HashMap::new(),
            cleartext_http_vars: HashSet::new(),
            redos_regex_vars: HashSet::new(),
            cookie_vars: HashSet::new(),
            maybe_null_vars: HashSet::new(),
            buffer_vars: HashSet::new(),
            wrapped_buffer_target: HashMap::new(),
            stack_array_vars: HashSet::new(),
            var_buf_cap: HashMap::new(),
            var_buf_byte_cap: HashMap::new(),
            loop_var_max_const: HashMap::new(),
            loop_var_min_const: HashMap::new(),
            heap_alloc_vars: HashSet::new(),
            c_ptr_vars: HashSet::new(),
            c_unsigned_vars: HashSet::new(),
            c_ptr_return_vars: HashSet::new(),
            c_uninit_vars: HashSet::new(),
            loaded_field_vars: HashSet::new(),
            written_prop_keys: HashSet::new(),
            written_prop_objs: HashSet::new(),
            var_dynamic_callee: HashMap::new(),
            var_exec_bin: HashMap::new(),
            apply_recv_var: None,
            encoded_vars: HashMap::new(),
            suppress_eager_path_ctor_sink: false,
            var_str_flags: HashMap::new(),
            var_from_call: HashMap::new(),
            var_lambda_fn: HashMap::new(),
            tmp_lambda_fn: HashMap::new(),
            lifted_lambdas: HashMap::new(),
            anon_field_getters: HashMap::new(),
            anon_ctor_field_vars: HashMap::new(),
            return_slot_index: 0,
            suppress_sinks: false,
            promise_resolve_param: None,
            promise_resolve_ret_var: None,
            config_parser_vars: HashSet::new(),
            charset_masks: Vec::new(),
            charset_mask_map: HashMap::new(),
            break_targets: Vec::new(),
            break_exit_snaps: Vec::new(),
            continue_targets: Vec::new(),
            noreturn_blocks: HashSet::new(),
            next_var: 0,
            call_sites: Vec::new(),
            direct_findings: Vec::new(),
            nested_functions: Vec::new(),
            call_locs: Vec::new(),
            speculative_sink_locs: Vec::new(),
            const_str_locs: Vec::new(),
        }
    }

    pub(super) fn intern_charset_mask(&mut self, cs: MapleCharSet128) -> u64 {
        if let Some(&idx) = self.charset_mask_map.get(&cs) {
            return idx;
        }
        let idx = self.charset_masks.len() as u64;
        self.charset_masks.push(cs);
        self.charset_mask_map.insert(cs, idx);
        idx
    }

    pub(super) fn record_derived_from(&mut self, child: u16, parent: u16) {
        if child == parent {
            return;
        }
        // Prevent cycles when walking the derivation chain (`child -> parent -> grandparent`)
        let mut cur = parent;
        for _ in 0..8 {
            if cur == child {
                return;
            }
            match self.derived_from.get(&cur) {
                Some(&next) => cur = next,
                None => break,
            }
        }
        self.derived_from.insert(child, parent);
    }

    pub(super) fn root_parent_var(&self, var_id: u16) -> Option<u16> {
        let mut cur = *self.derived_from.get(&var_id)?;
        for _ in 0..8 {
            match self.derived_from.get(&cur) {
                Some(&next) if next != cur => cur = next,
                _ => break,
            }
        }
        Some(cur)
    }

    fn collect_ancestor_vars(&self, var_id: u16, extra_parent: Option<u16>) -> Vec<u16> {
        let mut out = Vec::new();
        let mut cur = var_id;
        for _ in 0..8 {
            if let Some(&p) = self.derived_from.get(&cur) {
                if p == var_id || out.contains(&p) {
                    break;
                }
                out.push(p);
                cur = p;
            } else {
                break;
            }
        }
        if let Some(ep) = extra_parent
            && ep != var_id
            && !out.contains(&ep)
        {
            out.push(ep);
        }
        out
    }

    /// Collects all live exact copy-alias peers in `var_id`'s equivalence class (`a = b` with
    /// neither variable mutated since). Since `copy_alias_parent` is invalidated on ANY write or
    /// mutation to either side, `val(peer) == val(var_id)` holds identically at the guard point.
    fn collect_copy_alias_peers(&self, var_id: u16) -> Vec<u16> {
        let root = self
            .copy_alias_parent
            .get(&var_id)
            .copied()
            .unwrap_or(var_id);
        let mut peers = Vec::new();
        if root != var_id {
            peers.push(root);
        }
        for (&v, &parent) in &self.copy_alias_parent {
            if parent == root && v != var_id && !peers.contains(&v) {
                peers.push(v);
            }
        }
        peers
    }

    pub(super) fn snapshot_flow_state(&self) -> Box<FlowSnapshot> {
        Box::new(FlowSnapshot {
            var_const_str: self.var_const_str.clone(),
            var_const_int: self.var_const_int.clone(),
            var_list_items: self.var_list_items.clone(),
            var_str_flags: self.var_str_flags.clone(),
            c_uninit_vars: self.c_uninit_vars.clone(),
            path_confined_to_base: self.path_confined_to_base.clone(),
            ts_must_safe: self.ts_must_safe.clone(),
            ts_may_unsafe: self.ts_may_unsafe.clone(),
            file_may_unsafe_flags: self.file_may_unsafe_flags,
            wrapped_buffer_target: self.wrapped_buffer_target.clone(),
            copy_alias_parent: self.copy_alias_parent.clone(),
            var_null_init: self.var_null_init.clone(),
            var_parse_proof: self.var_parse_proof.clone(),
            bash_url_scheme_checked: self.bash_url_scheme_checked.clone(),
            bash_url_no_at: self.bash_url_no_at.clone(),
            trailing_only_nl_vars: self.trailing_only_nl_vars.clone(),
        })
    }

    pub(super) fn restore_flow_state(&mut self, snap: &FlowSnapshot) {
        self.var_const_str = snap.var_const_str.clone();
        self.var_const_int = snap.var_const_int.clone();
        self.var_list_items = snap.var_list_items.clone();
        self.var_str_flags = snap.var_str_flags.clone();
        self.c_uninit_vars = snap.c_uninit_vars.clone();
        self.path_confined_to_base = snap.path_confined_to_base.clone();
        self.ts_must_safe = snap.ts_must_safe.clone();
        self.ts_may_unsafe = snap.ts_may_unsafe.clone();
        self.file_may_unsafe_flags = snap.file_may_unsafe_flags;
        self.wrapped_buffer_target = snap.wrapped_buffer_target.clone();
        self.copy_alias_parent = snap.copy_alias_parent.clone();
        self.var_null_init = snap.var_null_init.clone();
        self.var_parse_proof = snap.var_parse_proof.clone();
        self.bash_url_scheme_checked = snap.bash_url_scheme_checked.clone();
        self.bash_url_no_at = snap.bash_url_no_at.clone();
        self.trailing_only_nl_vars = snap.trailing_only_nl_vars.clone();
    }

    pub(super) fn join_flow_states(&mut self, a: &FlowSnapshot, b: &FlowSnapshot) {
        let mut strs = HashMap::new();
        for (k, va) in &a.var_const_str {
            if b.var_const_str.get(k) == Some(va) {
                strs.insert(*k, va.clone());
            }
        }
        let mut ints = HashMap::new();
        for (k, va) in &a.var_const_int {
            if b.var_const_int.get(k) == Some(va) {
                ints.insert(*k, *va);
            }
        }
        let mut lists = HashMap::new();
        for (k, va) in &a.var_list_items {
            if b.var_list_items.get(k) == Some(va) {
                lists.insert(*k, va.clone());
            }
        }
        let mut sflags = HashMap::new();
        for (&k, &va) in &a.var_str_flags {
            if let Some(&vb) = b.var_str_flags.get(&k) {
                if va == vb {
                    sflags.insert(k, va);
                } else {
                    sflags.insert(k, va | vb | STR_FLAG_DYNAMIC);
                }
            }
        }
        let mut uninit = a.c_uninit_vars.clone();
        uninit.extend(b.c_uninit_vars.iter().copied());
        let mut confined = HashMap::new();
        for (&k, &ba) in &a.path_confined_to_base {
            if b.path_confined_to_base.get(&k) == Some(&ba) {
                confined.insert(k, ba);
            }
        }
        // Unified dual-lattice typestate join:
        // - MUST-safe: AND-join (intersection) — holds ONLY if proven on ALL incoming paths.
        // - MAY-unsafe: OR-join (union) — holds if enabled on ANY incoming path.
        let joined_must_safe = effects::join_must_safe(&a.ts_must_safe, &b.ts_must_safe);
        let joined_may_unsafe = effects::join_may_unsafe(&a.ts_may_unsafe, &b.ts_may_unsafe);
        let joined_file_unsafe = a.file_may_unsafe_flags | b.file_may_unsafe_flags;
        // Preserve wrapper->backing buffer mappings when consistent or introduced on one branch.
        let mut wrapped_buf = a.wrapped_buffer_target.clone();
        for (&k, &v) in &b.wrapped_buffer_target {
            wrapped_buf.entry(k).or_insert(v);
        }
        let mut copy_aliases = HashMap::new();
        for (&k, &pa) in &a.copy_alias_parent {
            if b.copy_alias_parent.get(&k) == Some(&pa) {
                copy_aliases.insert(k, pa);
            }
        }
        let null_inits: HashSet<u16> = a
            .var_null_init
            .intersection(&b.var_null_init)
            .copied()
            .collect();
        // Derived-parse proof join law: `parsed -> (src, cs)` survives at a CFG join IFF:
        // - BOTH incoming paths carry the exact same proof `(src, cs)`, OR
        // - One incoming path carries `(src, cs)` AND the other incoming path proves `parsed`
        //   is STILL `null`/`None` (`var_null_init`), so `parsed != null` can ONLY hold on the
        //   path where `src` passed the strict parser!
        let mut parse_proofs = HashMap::new();
        for (&p, &proof_a) in &a.var_parse_proof {
            if b.var_parse_proof.get(&p) == Some(&proof_a) || b.var_null_init.contains(&p) {
                parse_proofs.insert(p, proof_a);
            }
        }
        for (&p, &proof_b) in &b.var_parse_proof {
            if !parse_proofs.contains_key(&p) && a.var_null_init.contains(&p) {
                parse_proofs.insert(p, proof_b);
            }
        }
        let bash_scheme: HashSet<u16> = a
            .bash_url_scheme_checked
            .intersection(&b.bash_url_scheme_checked)
            .copied()
            .collect();
        let bash_no_at: HashSet<u16> = a
            .bash_url_no_at
            .intersection(&b.bash_url_no_at)
            .copied()
            .collect();
        let trailing_nl: HashSet<u16> = a
            .trailing_only_nl_vars
            .intersection(&b.trailing_only_nl_vars)
            .copied()
            .collect();
        self.var_const_str = strs;
        self.var_const_int = ints;
        self.var_list_items = lists;
        self.var_str_flags = sflags;
        self.c_uninit_vars = uninit;
        self.path_confined_to_base = confined;
        self.ts_must_safe = joined_must_safe;
        self.ts_may_unsafe = joined_may_unsafe;
        self.file_may_unsafe_flags = joined_file_unsafe;
        self.wrapped_buffer_target = wrapped_buf;
        self.copy_alias_parent = copy_aliases;
        self.var_null_init = null_inits;
        self.var_parse_proof = parse_proofs;
        self.bash_url_scheme_checked = bash_scheme;
        self.bash_url_no_at = bash_no_at;
        self.trailing_only_nl_vars = trailing_nl;
    }

    #[inline]
    pub(super) fn has_must_safe(&self, var: u16, flag: u64) -> bool {
        (self.ts_must_safe.get(&var).copied().unwrap_or(0) & flag) == flag
    }

    #[inline]
    pub(super) fn set_must_safe(&mut self, var: u16, flag: u64) {
        *self.ts_must_safe.entry(var).or_insert(0) |= flag;
    }

    #[inline]
    pub(super) fn clear_must_safe(&mut self, var: u16, flag: u64) {
        if let Some(v) = self.ts_must_safe.get_mut(&var) {
            *v &= !flag;
            if *v == 0 {
                self.ts_must_safe.remove(&var);
            }
        }
    }

    #[inline]
    pub(super) fn has_may_unsafe(&self, var: u16, flag: u64) -> bool {
        (self.ts_may_unsafe.get(&var).copied().unwrap_or(0) & flag) != 0
    }

    #[inline]
    pub(super) fn set_may_unsafe(&mut self, var: u16, flag: u64) {
        *self.ts_may_unsafe.entry(var).or_insert(0) |= flag;
    }

    #[inline]
    fn clear_may_unsafe(&mut self, var: u16, flag: u64) {
        if let Some(v) = self.ts_may_unsafe.get_mut(&var) {
            *v &= !flag;
            if *v == 0 {
                self.ts_may_unsafe.remove(&var);
            }
        }
    }

    pub(super) fn lookup_allowlist_charset(&self, raw_name: &str) -> Option<MapleCharSet128> {
        let norm = normalize_var_name(self.language, raw_name);
        self.var_ids
            .get(&norm)
            .and_then(|v| self.var_allowlist_charset.get(v).copied())
            .or_else(|| self.module_allowlists.get(&norm).copied())
    }

    pub(super) fn lookup_regex_charset(&self, raw_name: &str) -> Option<MapleCharSet128> {
        let norm = normalize_var_name(self.language, raw_name);
        self.var_ids
            .get(&norm)
            .and_then(|v| self.var_regex_charset.get(v).copied())
            .or_else(|| self.module_regexes.get(&norm).copied())
    }

    pub(super) fn lookup_regex_fullmatch_charset(&self, raw_name: &str) -> Option<MapleCharSet128> {
        let norm = normalize_var_name(self.language, raw_name);
        self.var_ids
            .get(&norm)
            .and_then(|v| {
                self.var_regex_charset
                    .get(v)
                    .or_else(|| self.var_regex_fullmatch_charset.get(v))
                    .copied()
            })
            .or_else(|| self.module_regexes.get(&norm).copied())
    }

    pub(super) fn collect_named_allowlists(&self) -> HashMap<String, MapleCharSet128> {
        let mut out = self.module_allowlists.clone();
        for (name, &vid) in &self.var_ids {
            if let Some(&cs) = self.var_allowlist_charset.get(&vid) {
                out.insert(name.clone(), cs);
            }
        }
        out
    }

    pub(super) fn collect_named_allowlist_has_empty(&self) -> HashSet<String> {
        let mut out = self.module_allowlist_has_empty.clone();
        for (name, &vid) in &self.var_ids {
            if self.var_allowlist_has_empty.contains(&vid) {
                out.insert(name.clone());
            }
        }
        out
    }

    pub(super) fn collect_named_regexes(&self) -> HashMap<String, MapleCharSet128> {
        let mut out = self.module_regexes.clone();
        for (name, &vid) in &self.var_ids {
            if let Some(&cs) = self.var_regex_charset.get(&vid) {
                out.insert(name.clone(), cs);
            }
        }
        out
    }

    pub(super) fn collect_bash_tainted_vars(&self) -> HashMap<String, u64> {
        let mut out = HashMap::new();
        for (name, &vid) in &self.var_ids {
            if let Some(&sm) = self.var_source_mask.get(&vid)
                && sm != 0
            {
                out.insert(name.clone(), sm);
            }
        }
        out
    }

    pub(super) fn record_var_type(&mut self, var_name: &str, raw_type: &str) {
        let norm = normalize_var_name(self.language, var_name);
        if let Some(clean_ty) = normalize_type_name(raw_type)
            && !norm.is_empty()
        {
            self.var_types.insert(norm, clean_ty);
        }
    }

    pub(super) fn seed_class_fields(&mut self, class_fields: &[HashMap<String, String>]) {
        for map in class_fields {
            for (fname, ftype) in map {
                self.var_types.insert(fname.clone(), ftype.clone());
                self.var_types
                    .insert(format!("this.{fname}"), ftype.clone());
                self.var_types
                    .insert(format!("self.{fname}"), ftype.clone());
            }
        }
    }

    /// Propagates immutable (`val` in Kotlin, `let` in Swift — NEVER `var`) enclosing/class-scope
    /// constant string, resolved type, and trusted non-root dir bindings into an inner method or
    /// trailing-lambda `FnBuilder`, skipping any name shadowed by `shadowed_params`.
    pub(super) fn seed_inherited_immutable_bindings(
        &mut self,
        parent: &FnBuilder<'_>,
        shadowed_params: &[(String, String)],
    ) {
        let shadowed: HashSet<String> = shadowed_params
            .iter()
            .map(|(n, _)| normalize_var_name(self.language, n))
            .collect();
        for (name, cs) in &parent.immutable_const_strs {
            if shadowed.contains(name) {
                continue;
            }
            self.immutable_const_strs.insert(name.clone(), cs.clone());
            let v = self.get_or_alloc_var(name);
            self.var_const_str.insert(v, cs.clone());
        }
        for (name, ty) in &parent.immutable_var_types {
            if shadowed.contains(name) {
                continue;
            }
            self.immutable_var_types.insert(name.clone(), ty.clone());
            self.var_types.insert(name.clone(), ty.clone());
            let v = self.get_or_alloc_var(name);
            self.var_resolved_type.insert(v, ty.clone());
            if matches!(ty.as_str(), "Path" | "File" | "URL" | "PathBuf" | "Dir") {
                self.path_vars.insert(v);
            }
        }
        for name in &parent.immutable_trusted_dirs {
            if shadowed.contains(name) {
                continue;
            }
            self.immutable_trusted_dirs.insert(name.clone());
            let v = self.get_or_alloc_var(name);
            self.trusted_non_root_dir_vars.insert(v);
            self.path_vars.insert(v);
        }
        for name in &parent.immutable_trusted_prefixes {
            if shadowed.contains(name) {
                continue;
            }
            self.immutable_trusted_prefixes.insert(name.clone());
            let v = self.get_or_alloc_var(name);
            self.trusted_base_prefix_with_sep_vars.insert(v, None);
            self.path_vars.insert(v);
        }
    }

    pub(super) fn clear_immutable_binding(&mut self, name: &str) {
        let norm = normalize_var_name(self.language, name);
        self.immutable_const_strs.remove(&norm);
        self.immutable_var_types.remove(&norm);
        self.immutable_trusted_dirs.remove(&norm);
        self.immutable_trusted_prefixes.remove(&norm);
    }

    pub(super) fn record_immutable_binding_from_var(&mut self, name: &str, v: u16) {
        let norm = normalize_var_name(self.language, name);
        self.clear_immutable_binding(&norm);
        if self.var_source_mask.get(&v).copied().unwrap_or(0) != 0
            || self.var_param_origin.contains_key(&v)
        {
            return;
        }
        if let Some(cs) = self.var_const_str.get(&v).cloned() {
            self.immutable_const_strs.insert(norm.clone(), cs);
        }
        if let Some(ty) = self
            .var_resolved_type
            .get(&v)
            .cloned()
            .or_else(|| self.var_types.get(&norm).cloned())
        {
            self.immutable_var_types.insert(norm.clone(), ty);
        }
        if self.trusted_non_root_dir_vars.contains(&v) {
            self.immutable_trusted_dirs.insert(norm.clone());
        }
        if self
            .trusted_base_prefix_with_sep_vars
            .get(&v)
            .is_some_and(|base_opt| base_opt.is_none())
        {
            self.immutable_trusted_prefixes.insert(norm);
        }
    }

    pub(super) fn lookup_var_type(&self, receiver: Option<&str>) -> Option<String> {
        let r = receiver?.trim();
        if r.is_empty() {
            return None;
        }
        let norm = normalize_var_name(self.language, r);
        if let Some(ty) = self.var_types.get(&norm) {
            return Some(ty.clone());
        }
        if let Some(leaf) = norm.rsplit(['.', ':', '>']).next()
            && let Some(ty) = self.var_types.get(leaf)
        {
            return Some(ty.clone());
        }
        None
    }

    pub(super) fn has_instructions(&self) -> bool {
        self.block_insts.iter().any(|v| !v.is_empty())
    }

    pub(super) fn new_block(&mut self) -> u32 {
        let id = self.blocks.len() as u32;
        self.blocks.push(MapleBlock::default());
        self.block_insts.push(Vec::new());
        self.terminated.push(false);
        id
    }

    pub(super) fn switch_to(&mut self, block: u32) {
        self.cur_block = block;
    }

    pub(super) fn is_cur_terminated(&self) -> bool {
        self.terminated
            .get(self.cur_block as usize)
            .copied()
            .unwrap_or(false)
    }

    pub(super) fn mark_terminated(&mut self) {
        if let Some(t) = self.terminated.get_mut(self.cur_block as usize) {
            *t = true;
        }
    }

    pub(super) fn connect_fallthrough(&mut self, from: u32, to: u32) {
        if !self.terminated[from as usize] {
            let blk = &mut self.blocks[from as usize];
            if blk.succ_true == MAPLE_NO_BLOCK {
                blk.succ_true = to;
            }
        }
    }

    pub(super) fn set_branch_edges(&mut self, from: u32, succ_true: u32, succ_false: u32) {
        let blk = &mut self.blocks[from as usize];
        blk.succ_true = succ_true;
        blk.succ_false = succ_false;
    }

    pub(super) fn alloc_tmp(&mut self) -> u16 {
        let id = self.next_var.min(MAX_VAR_ID);
        if self.next_var <= MAX_VAR_ID {
            self.next_var += 1;
        }
        id
    }

    pub(super) fn get_or_alloc_var(&mut self, name: &str) -> u16 {
        let norm = normalize_var_name(self.language, name);
        if let Some(&id) = self.var_ids.get(&norm) {
            id
        } else {
            let id = self.alloc_tmp();
            self.var_ids.insert(norm, id);
            id
        }
    }

    pub(super) fn emit(&mut self, inst: MapleInst, span: (u32, u32)) -> (u32, usize) {
        let blk = self.cur_block;
        let list = &mut self.block_insts[blk as usize];
        let local_idx = list.len();
        if matches!(inst.op, OP_SINK | OP_CALL_SUMMARY | OP_RETURN)
            && !self.trailing_only_nl_vars.is_empty()
        {
            self.trailing_only_nl_sinks_by_block.push((
                blk,
                local_idx,
                self.trailing_only_nl_vars.iter().copied().collect(),
            ));
        }
        list.push((inst, span));
        (blk, local_idx)
    }

    pub(super) fn emit_const_int(&mut self, val: i64, span: (u32, u32)) -> u16 {
        let dst = self.alloc_tmp();
        self.emit(
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: pack_const_int(val) as u64,
            },
            span,
        );
        self.var_const_int.insert(dst, val);
        dst
    }

    pub(super) fn emit_const_str(&mut self, val: &str, span: (u32, u32)) -> u16 {
        let dst = self.alloc_tmp();
        let hash = fnv1a_56(val.as_bytes());
        let (blk, local_idx) = self.emit(
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: pack_const_str(hash) as u64,
            },
            span,
        );
        self.const_str_locs
            .push((blk, local_idx, truncate_utf8_bytes(val, 1024).to_string()));
        self.var_const_str.insert(dst, val.to_string());
        let mut flags = STR_FLAG_IS_STR;
        let trimmed_lower = val.trim_start().to_ascii_lowercase();
        if trimmed_lower.starts_with("http://") || trimmed_lower.starts_with("https://") {
            flags |= STR_FLAG_URL_PREFIX;
            self.url_derived_vars.insert(dst);
        }
        if trimmed_lower.starts_with("redirect:") {
            flags |= STR_FLAG_HINT_REDIRECT;
        }
        if looks_like_sql_text(val)
            || trimmed_lower.starts_with("select ")
            || trimmed_lower.starts_with("insert into ")
            || trimmed_lower.starts_with("update ")
            || trimmed_lower.starts_with("delete from ")
        {
            flags |= STR_FLAG_HINT_SQL;
        }
        if looks_like_html_template(val) || contains_real_html_tag(val) {
            flags |= STR_FLAG_HINT_HTML;
        }
        if looks_like_bash_text(val) {
            flags |= STR_FLAG_HINT_BASH;
        }
        self.var_str_flags.insert(dst, flags);
        if let Some(m) = catalog::check_secret_literal_value(val) {
            self.push_direct(m.rule_id, span, m.message, val);
        }
        dst
    }

    pub(super) fn emit_unknown_clean(&mut self, span: (u32, u32)) -> u16 {
        let dst = self.alloc_tmp();
        self.emit(
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: CONST_TOP_VAL as u64,
            },
            span,
        );
        dst
    }

    pub(super) fn invalidate_container_immutability(&mut self, obj_var: u16) {
        self.const_value_maps.remove(&obj_var);
        self.var_allowlist_charset.remove(&obj_var);
        self.var_allowlist_has_empty.remove(&obj_var);
        self.var_allowlist_has_non_str.remove(&obj_var);
        if let Some(name) = self
            .var_ids
            .iter()
            .find_map(|(k, &v)| (v == obj_var).then(|| k.clone()))
        {
            self.module_allowlists.remove(&name);
            self.module_allowlist_has_empty.remove(&name);
        }
    }

    pub(super) fn invalidate_copy_aliases(&mut self, v: u16) {
        self.copy_alias_parent.remove(&v);
        self.copy_alias_parent.retain(|_, &mut parent| parent != v);
        // Also invalidate relational derived-parse proofs, error-validator proofs, null-init
        // facts, and Bash URL scheme/authority facts whenever `v` is written or mutated!
        self.var_null_init.remove(&v);
        self.var_parse_proof.remove(&v);
        self.var_parse_proof.retain(|_, (src, _)| *src != v);
        self.var_err_validator.remove(&v);
        self.var_err_validator
            .retain(|_, (target_v, _, _, _)| *target_v != v);
        self.bash_url_scheme_checked.remove(&v);
        self.bash_url_no_at.remove(&v);
        self.bash_url_authority_from.remove(&v);
        self.bash_url_authority_from.retain(|_, src| *src != v);
        self.bash_url_host_auth.remove(&v);
        self.bash_url_host_auth
            .retain(|_, (auth_v, url_v)| *auth_v != v && *url_v != v);
        self.trailing_only_nl_vars.remove(&v);
        self.local_path_prefix_vars.remove(&v);
        self.php_file_content_var.remove(&v);
    }

    pub(super) fn emit_copy_metadata(&mut self, dst: u16, src: u16) {
        if let Some(&p) = self.var_param_origin.get(&src) {
            self.var_param_origin.insert(dst, p);
        } else {
            self.var_param_origin.remove(&dst);
        }
        if let Some(&m) = self.var_sanitize_mask.get(&src) {
            self.var_sanitize_mask.insert(dst, m);
        } else {
            self.var_sanitize_mask.remove(&dst);
        }
        if let Some(s) = self.var_const_str.get(&src).cloned() {
            self.var_const_str.insert(dst, s);
        } else {
            self.var_const_str.remove(&dst);
        }
        if let Some(&n) = self.var_const_int.get(&src) {
            self.var_const_int.insert(dst, n);
        } else {
            self.var_const_int.remove(&dst);
        }
        if let Some(items) = self.var_list_items.get(&src).cloned() {
            self.var_list_items.insert(dst, items);
        } else {
            self.var_list_items.remove(&dst);
        }
        if let Some(entries) = self.var_dict_entries.get(&src).cloned() {
            self.var_dict_entries.insert(dst, entries);
        } else {
            self.var_dict_entries.remove(&dst);
        }
        if let Some(&cs) = self.var_regex_charset.get(&src) {
            self.var_regex_charset.insert(dst, cs);
        } else {
            self.var_regex_charset.remove(&dst);
        }
        if self.var_regex_finite_enum.contains(&src) {
            self.var_regex_finite_enum.insert(dst);
        } else {
            self.var_regex_finite_enum.remove(&dst);
        }
        if let Some(&cs) = self.var_regex_fullmatch_charset.get(&src) {
            self.var_regex_fullmatch_charset.insert(dst, cs);
        } else {
            self.var_regex_fullmatch_charset.remove(&dst);
        }
        if self.cgi_redirect_header_vars.contains(&src) {
            self.cgi_redirect_header_vars.insert(dst);
        } else {
            self.cgi_redirect_header_vars.remove(&dst);
        }
        if let Some(&cs) = self.var_allowlist_charset.get(&src) {
            self.var_allowlist_charset.insert(dst, cs);
        } else {
            self.var_allowlist_charset.remove(&dst);
        }
        if self.var_allowlist_has_empty.contains(&src) {
            self.var_allowlist_has_empty.insert(dst);
        } else {
            self.var_allowlist_has_empty.remove(&dst);
        }
        if self.var_allowlist_has_non_str.contains(&src) {
            self.var_allowlist_has_non_str.insert(dst);
        } else {
            self.var_allowlist_has_non_str.remove(&dst);
        }
        if let Some(&mm) = self.var_map_membership.get(&src) {
            self.var_map_membership.insert(dst, mm);
        } else {
            self.var_map_membership.remove(&dst);
        }
        if let Some(&ev) = self.var_err_validator.get(&src) {
            self.var_err_validator.insert(dst, ev);
        } else {
            self.var_err_validator.remove(&dst);
        }
        if let Some(&parent) = self.derived_from.get(&src) {
            if parent != dst {
                self.derived_from.insert(dst, parent);
            }
        } else {
            self.derived_from.remove(&dst);
        }
        if self.url_derived_vars.contains(&src) {
            self.url_derived_vars.insert(dst);
        } else {
            self.url_derived_vars.remove(&dst);
        }
        if self.url_host_vars.contains(&src) {
            self.url_host_vars.insert(dst);
        } else {
            self.url_host_vars.remove(&dst);
        }
        if self.url_scheme_vars.contains(&src) {
            self.url_scheme_vars.insert(dst);
        } else {
            self.url_scheme_vars.remove(&dst);
        }
        if self.trailing_only_nl_vars.contains(&src) {
            self.trailing_only_nl_vars.insert(dst);
        } else {
            self.trailing_only_nl_vars.remove(&dst);
        }
        if self.local_path_prefix_vars.contains(&src) {
            self.local_path_prefix_vars.insert(dst);
        } else {
            self.local_path_prefix_vars.remove(&dst);
        }
        if let Some(&body_v) = self.php_response_body_var.get(&src) {
            self.php_response_body_var.insert(dst, body_v);
        } else {
            self.php_response_body_var.remove(&dst);
        }
        if let Some(&content_v) = self.php_file_content_var.get(&src) {
            self.php_file_content_var.insert(dst, content_v);
        } else {
            self.php_file_content_var.remove(&dst);
        }
        if self.bash_url_scheme_checked.contains(&src) {
            self.bash_url_scheme_checked.insert(dst);
        }
        if self.bash_url_no_at.contains(&src) {
            self.bash_url_no_at.insert(dst);
        }
        if let Some(&url_v) = self.bash_url_authority_from.get(&src) {
            self.bash_url_authority_from.insert(dst, url_v);
        }
        if let Some(&ha) = self.bash_url_host_auth.get(&src) {
            self.bash_url_host_auth.insert(dst, ha);
        }
        if self.path_vars.contains(&src) {
            self.path_vars.insert(dst);
        } else {
            self.path_vars.remove(&dst);
        }
        if self.canonicalized_path_vars.contains(&src) {
            self.canonicalized_path_vars.insert(dst);
        } else {
            self.canonicalized_path_vars.remove(&dst);
        }
        if self.trusted_non_root_dir_vars.contains(&src) {
            self.trusted_non_root_dir_vars.insert(dst);
        } else {
            self.trusted_non_root_dir_vars.remove(&dst);
        }
        if self.typed_dir_param_vars.contains(&src) {
            self.typed_dir_param_vars.insert(dst);
        } else {
            self.typed_dir_param_vars.remove(&dst);
        }
        if let Some(&base_opt) = self.trusted_base_prefix_with_sep_vars.get(&src) {
            self.trusted_base_prefix_with_sep_vars.insert(dst, base_opt);
        } else {
            self.trusted_base_prefix_with_sep_vars.remove(&dst);
        }
        if let Some(&base_v) = self.path_confined_to_base.get(&src) {
            self.path_confined_to_base.insert(dst, base_v);
        } else {
            self.path_confined_to_base.remove(&dst);
        }
        if let Some(&flags) = self.ts_must_safe.get(&src) {
            self.ts_must_safe.insert(dst, flags);
        } else {
            self.ts_must_safe.remove(&dst);
        }
        if let Some(&flags) = self.ts_may_unsafe.get(&src) {
            self.ts_may_unsafe.insert(dst, flags);
        } else {
            self.ts_may_unsafe.remove(&dst);
        }
        if let Some(&kv) = self.var_entry_kv.get(&src) {
            self.var_entry_kv.insert(dst, kv);
        } else {
            self.var_entry_kv.remove(&dst);
        }
        if self.rust_shell_child_vars.contains(&src) {
            self.rust_shell_child_vars.insert(dst);
        } else {
            self.rust_shell_child_vars.remove(&dst);
        }
        if self.rust_shell_stdin_vars.contains(&src) {
            self.rust_shell_stdin_vars.insert(dst);
        } else {
            self.rust_shell_stdin_vars.remove(&dst);
        }
        if self.rust_html_response_vars.contains(&src) {
            self.rust_html_response_vars.insert(dst);
        } else {
            self.rust_html_response_vars.remove(&dst);
        }
        if let Some(sb) = self.rust_struct_lit_bindings.get(&src).cloned() {
            self.rust_struct_lit_bindings.insert(dst, sb);
        } else {
            self.rust_struct_lit_bindings.remove(&dst);
        }
        if self.const_value_maps.contains(&src) {
            self.const_value_maps.insert(dst);
        } else {
            self.const_value_maps.remove(&dst);
        }
        if self.var_numeric_scalar.contains(&src) {
            self.var_numeric_scalar.insert(dst);
        } else {
            self.var_numeric_scalar.remove(&dst);
        }
        if let Some(rty) = self.var_resolved_type.get(&src).cloned() {
            self.var_resolved_type.insert(dst, rty);
        } else {
            self.var_resolved_type.remove(&dst);
        }
        if let Some(&ub) = self.var_nonneg_upper_bound.get(&src) {
            self.var_nonneg_upper_bound.insert(dst, ub);
        } else {
            self.var_nonneg_upper_bound.remove(&dst);
        }
        if let Some(&sc) = self.var_stripped_chars.get(&src) {
            self.var_stripped_chars.insert(dst, sc);
        } else {
            self.var_stripped_chars.remove(&dst);
        }
        if let Some(&pre) = self.var_pre_strip_var.get(&src) {
            self.var_pre_strip_var.insert(dst, pre);
        } else {
            self.var_pre_strip_var.remove(&dst);
        }
        if let Some(ed) = self.var_escaped_delim.get(&src).cloned() {
            self.var_escaped_delim.insert(dst, ed);
        } else {
            self.var_escaped_delim.remove(&dst);
        }
        if let Some(od) = self.var_open_delim.get(&src).cloned() {
            self.var_open_delim.insert(dst, od);
        } else {
            self.var_open_delim.remove(&dst);
        }
        if self.cleartext_http_vars.contains(&src) {
            self.cleartext_http_vars.insert(dst);
        } else {
            self.cleartext_http_vars.remove(&dst);
        }
        if self.redos_regex_vars.contains(&src) {
            self.redos_regex_vars.insert(dst);
        } else {
            self.redos_regex_vars.remove(&dst);
        }
        if self.cookie_vars.contains(&src) {
            self.cookie_vars.insert(dst);
        } else {
            self.cookie_vars.remove(&dst);
        }
        if self.maybe_null_vars.contains(&src) {
            self.maybe_null_vars.insert(dst);
        } else {
            self.maybe_null_vars.remove(&dst);
        }
        if self.buffer_vars.contains(&src) {
            self.buffer_vars.insert(dst);
        } else {
            self.buffer_vars.remove(&dst);
        }
        if let Some(&backing) = self.wrapped_buffer_target.get(&src) {
            self.wrapped_buffer_target.insert(dst, backing);
        } else {
            self.wrapped_buffer_target.remove(&dst);
        }
        if self.stack_array_vars.contains(&src) {
            self.stack_array_vars.insert(dst);
        } else {
            self.stack_array_vars.remove(&dst);
        }
        if let Some(&cap) = self.var_buf_cap.get(&src) {
            self.var_buf_cap.insert(dst, cap);
        } else {
            self.var_buf_cap.remove(&dst);
        }
        if let Some(&bcap) = self.var_buf_byte_cap.get(&src) {
            self.var_buf_byte_cap.insert(dst, bcap);
        } else {
            self.var_buf_byte_cap.remove(&dst);
        }
        if let Some(bin) = self.var_exec_bin.get(&src).cloned() {
            self.var_exec_bin.insert(dst, bin);
        } else {
            self.var_exec_bin.remove(&dst);
        }
        if let Some(&f) = self.var_str_flags.get(&src) {
            self.var_str_flags.insert(dst, f);
        } else {
            self.var_str_flags.remove(&dst);
        }
        if let Some(&cs) = self.var_from_call.get(&src) {
            self.var_from_call.insert(dst, cs);
        } else {
            self.var_from_call.remove(&dst);
        }
        if let Some(&sm) = self.var_source_mask.get(&src) {
            self.var_source_mask.insert(dst, sm);
        } else {
            self.var_source_mask.remove(&dst);
        }
        if let Some(cbs) = self.var_attached_callbacks.get(&src).cloned() {
            self.var_attached_callbacks.insert(dst, cbs);
        } else {
            self.var_attached_callbacks.remove(&dst);
        }
        if let Some(&orig) = self.encoded_vars.get(&src) {
            self.encoded_vars.insert(dst, orig);
        } else {
            self.encoded_vars.remove(&dst);
        }
        if let Some(dc) = self.var_dynamic_callee.get(&src).cloned() {
            self.var_dynamic_callee.insert(dst, dc);
        } else {
            self.var_dynamic_callee.remove(&dst);
        }
        if self.c_ptr_return_vars.contains(&src) {
            self.c_ptr_return_vars.insert(dst);
        } else {
            self.c_ptr_return_vars.remove(&dst);
        }
        if self.c_unsigned_vars.contains(&src) {
            self.c_unsigned_vars.insert(dst);
        }
        if self.c_ptr_vars.contains(&src) {
            self.c_ptr_vars.insert(dst);
        }
        if self.heap_alloc_vars.contains(&src) {
            self.heap_alloc_vars.insert(dst);
        }
        if self.loaded_field_vars.contains(&src) {
            self.loaded_field_vars.insert(dst);
        } else {
            self.loaded_field_vars.remove(&dst);
        }
        if let Some(lname) = self.tmp_lambda_fn.get(&src).cloned() {
            self.tmp_lambda_fn.insert(dst, lname);
        } else {
            self.tmp_lambda_fn.remove(&dst);
        }
    }

    pub(super) fn emit_merge_metadata(&mut self, dst: u16, lhs: u16, rhs: u16) {
        if let Some(&p) = self
            .var_param_origin
            .get(&lhs)
            .or_else(|| self.var_param_origin.get(&rhs))
        {
            self.var_param_origin.insert(dst, p);
        }
        let sm = self.var_source_mask.get(&lhs).copied().unwrap_or(0)
            | self.var_source_mask.get(&rhs).copied().unwrap_or(0);
        if sm != 0 {
            self.var_source_mask.insert(dst, sm);
        }
        let lf = self.var_str_flags.get(&lhs).copied().unwrap_or(0);
        let rf = self.var_str_flags.get(&rhs).copied().unwrap_or(0);
        let is_dynamic = !self.var_const_str.contains_key(&lhs)
            || !self.var_const_str.contains_key(&rhs)
            || ((lf | rf) & STR_FLAG_DYNAMIC) != 0;
        let combined = ((lf | rf) & !(STR_FLAG_URL_PREFIX | STR_FLAG_HINT_REDIRECT))
            | (lf & (STR_FLAG_URL_PREFIX | STR_FLAG_HINT_REDIRECT))
            | STR_FLAG_IS_STR
            | if is_dynamic { STR_FLAG_DYNAMIC } else { 0 };
        if self.url_derived_vars.contains(&lhs) || (lf & STR_FLAG_URL_PREFIX) != 0 {
            self.url_derived_vars.insert(dst);
        }
        if self.local_path_prefix_vars.contains(&lhs)
            || self.var_const_str.get(&lhs).is_some_and(|s| {
                let bytes = s.as_bytes();
                let is_proto_rel = bytes.starts_with(b"//") || bytes.starts_with(b"\\\\");
                let is_url = s.to_ascii_lowercase().starts_with("http://")
                    || s.to_ascii_lowercase().starts_with("https://")
                    || s.contains("://");
                let is_unix_or_rel = bytes.starts_with(b"/")
                    || bytes.starts_with(b"./")
                    || bytes.starts_with(b"../")
                    || bytes.starts_with(b".\\")
                    || bytes.starts_with(b"..\\");
                let is_win_drive = bytes.len() >= 3
                    && bytes[0].is_ascii_alphabetic()
                    && bytes[1] == b':'
                    && matches!(bytes[2], b'\\' | b'/');
                !is_proto_rel && !is_url && (is_unix_or_rel || is_win_drive)
            })
        {
            self.local_path_prefix_vars.insert(dst);
        }
        self.trailing_only_nl_vars.remove(&dst);
        if self.cgi_redirect_header_vars.contains(&lhs) {
            self.cgi_redirect_header_vars.insert(dst);
        }
        self.var_const_str.remove(&dst);
        self.var_const_int.remove(&dst);
        self.trusted_non_root_dir_vars.remove(&dst);
        self.typed_dir_param_vars.remove(&dst);
        self.trusted_base_prefix_with_sep_vars.remove(&dst);
        self.path_confined_to_base.remove(&dst);
        self.var_str_flags.insert(dst, combined);
    }

    pub(super) fn record_class_field_flow(&mut self, field_name: &str, flow: FieldFlow) {
        if let Some(ref cls) = self.class_name {
            let key = (cls.clone(), field_name.to_string());
            merge_field_flow(&mut self.class_field_flows, key.clone(), flow);
            merge_field_flow(&mut self.written_class_fields, key, flow);
        }
    }

    pub(super) fn record_factory_return_type(&mut self, ty: &str) {
        if let Some(clean) = normalize_type_name(ty)
            && !is_non_factory_builtin_type(&clean)
            && !self.factory_returns.contains(&clean)
        {
            self.factory_returns.push(clean);
        }
    }

    pub(super) fn seed_params(&mut self, params: &[(String, String)], has_route_decorator: bool) {
        let mut p_idx: u8 = 0;
        for (pname, ptype) in params {
            let norm = normalize_var_name(self.language, pname);
            if norm.is_empty() {
                continue;
            }
            // Receiver pseudo-parameters (`self`, `cls`, `this`) are allocated as clean local
            // variables and do NOT consume a `param_tag_bit` slot so `obj.method(x)` (`OP_ARG aux=0`)
            // aligns 1:1 with the callee's `param_tag_bit(0)`.
            if matches!(norm.as_str(), "self" | "cls" | "this") {
                let _ = self.get_or_alloc_var(&norm);
                continue;
            }
            self.param_names.push(norm.clone());
            // A parameter shadowing a module/type-level constant allowlist is dynamic (not constant!).
            self.module_allowlists.remove(&norm);
            self.module_allowlist_has_empty.remove(&norm);
            let norm_ty_opt = extract_param_type_name(&norm, ptype);
            if let Some(ref clean_ty) = norm_ty_opt {
                self.var_types.insert(norm.clone(), clean_ty.clone());
            }
            let is_trusted_infra_param = is_trusted_infra_param_type(&norm, ptype);
            let is_exception_param = norm_ty_opt.as_deref().is_some_and(|t| {
                let tl = t.to_ascii_lowercase();
                matches!(
                    tl.as_str(),
                    "exception" | "throwable" | "error" | "nserror" | "localizederror"
                ) || tl.ends_with("exception")
                    || tl.ends_with("throwable")
                    || tl.ends_with("error")
            });
            let v = self.get_or_alloc_var(&norm);
            self.param_vars.push(v);
            let cur_p = p_idx;
            p_idx = p_idx.saturating_add(1);
            if (cur_p as usize) < MAPLE_MAX_PARAMS {
                self.var_param_origin.insert(v, cur_p);
            }
            let tag_bit = param_tag_bit(cur_p);
            let mut mask = if is_trusted_infra_param {
                0
            } else if self.is_entrypoint {
                let entry_taint = catalog::entrypoint_param_taint(
                    self.language,
                    &self.name,
                    &norm,
                    ptype,
                    has_route_decorator,
                );
                if entry_taint != 0 {
                    let oob_bit = if matches!(self.language, "c" | "cpp")
                        && (entry_taint & maple_abi::ALL_SOURCE_BITS) != 0
                    {
                        HAZ_MEM_OOB
                    } else {
                        0
                    };
                    tag_bit | entry_taint | oob_bit
                } else if tag_bit != 0 {
                    // Seed non-source params on entrypoint-signature helpers (e.g.,
                    // `doSomething(HttpServletRequest req, String param)`) with symbolic
                    // hazard bits (without `ALL_SOURCE_BITS`) so Pass 1 computes exact
                    // inter-procedural summaries while Pass 3 never false-positives!
                    ALL_INJECTION_HAZ | tag_bit
                } else {
                    0
                }
            } else if is_c_or_cpp(self.language) && norm == "argv" {
                tag_bit | maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ | HAZ_MEM_OOB
            } else if tag_bit != 0 {
                // Non-entrypoint helper params carry symbolic hazards + param tag bit (without
                // `ALL_SOURCE_BITS`) so Pass 1 extracts non-zero `param_to_ret` / `param_to_sink` /
                // `param_to_receiver` summaries while Pass 3 distinguishes true attacker-sourced hits.
                ALL_INJECTION_HAZ | tag_bit
            } else {
                0
            };
            if is_exception_param {
                // Caught exceptions / error objects are not attacker-controlled log-injection channels.
                mask &= !HAZ_LOGI;
            }
            if mask != 0 {
                self.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst: v,
                        src1: 0,
                        src2: 0,
                        imm: mask,
                    },
                    self.fn_span,
                );
                if (mask & maple_abi::ALL_SOURCE_BITS) != 0 {
                    self.var_source_mask
                        .insert(v, mask & !maple_abi::PARAM_TAG_MASK);
                }
            }
            // Typed scalar primitive narrowing (Challenger 4.1):
            // Applies to statically typed / PHP 7-8 typed languages (NEVER Python or TS/JS!).
            // Inspects RAW `ptype` BEFORE stripping `*`/`[]`/`&`/`|` (rejecting ALL pointers,
            // arrays, slices, generics, unions), NEVER narrows `char`/`Character`/`wchar_t`/`rune`/
            // `byte`/`u8`/`i8`, gives exact int/float/bool/UUID charsets, and clears ONLY
            // `ALL_INJECTION_HAZ` (NEVER `HAZ_MEM_OOB` or `ALL_SOURCE_BITS`)!
            if matches!(
                self.language,
                "php"
                    | "php_only"
                    | "java"
                    | "csharp"
                    | "go"
                    | "rust"
                    | "c"
                    | "cpp"
                    | "kotlin"
                    | "swift"
            ) && let Some((cs, is_numeric_scalar)) =
                classify_typed_scalar_param_charset(self.language, ptype, &norm)
            {
                let mask_idx = self.intern_charset_mask(cs);
                self.emit(
                    MapleInst {
                        op: OP_CHARSET_GUARD,
                        aux: 0,
                        dst: 0,
                        src1: v,
                        src2: 0,
                        imm: mask_idx,
                    },
                    self.fn_span,
                );
                let clear_mask = charset::hazards_cleared_by_charset(cs);
                if clear_mask != 0 {
                    self.emit(
                        MapleInst {
                            op: OP_GUARD_SANITIZE,
                            aux: 0,
                            dst: v,
                            src1: v,
                            src2: 0,
                            imm: clear_mask,
                        },
                        self.fn_span,
                    );
                }
                if matches!(self.language, "php" | "php_only") && is_numeric_scalar {
                    self.var_numeric_scalar.insert(v);
                }
            }
            if !is_trusted_infra_param && catalog::is_request_handle_param(&norm, ptype) {
                self.var_source_mask
                    .entry(v)
                    .and_modify(|m| *m |= maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ)
                    .or_insert(maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
            }
            // Relational path confinement: track compile-time-typed directory parameters
            // (`File`, `java.io.File`, `Path`, `java.nio.file.Path`, `URL`, `Foundation.URL`,
            // `PathBuf`, `Dir` — NEVER raw `String`!) ONLY when untainted (`var_source_mask == 0`).
            if self.var_source_mask.get(&v).copied().unwrap_or(0) == 0
                && let Some(dir_ty) = typed_dir_param_leaf_type(self.language, &norm, ptype)
            {
                self.typed_dir_param_vars.insert(v);
                self.path_vars.insert(v);
                self.var_resolved_type.insert(v, dir_ty.to_string());
                self.var_types
                    .entry(norm.clone())
                    .or_insert_with(|| dir_ty.to_string());
            }
        }
    }

    pub(super) fn push_direct(
        &mut self,
        rule_id: u32,
        span: (u32, u32),
        message: String,
        matched: &str,
    ) {
        if self.suppress_sinks {
            return;
        }
        let already = self
            .direct_findings
            .iter()
            .any(|f| f.rule_id == rule_id && f.start_byte == span.0 && f.end_byte == span.1);
        if !already {
            self.direct_findings.push(DirectFinding {
                rule_id,
                file_id: self.file_id,
                function_name: self.qualified_name.clone(),
                start_byte: span.0,
                end_byte: span.1,
                message,
                matched_text: truncate_text(matched, 160),
            });
        }
    }

    pub(super) fn finish(
        mut self,
        func_id: u32,
    ) -> (LoweredFunction, Vec<LoweredFunction>, Vec<DirectFinding>) {
        let mut block_offsets = Vec::with_capacity(self.blocks.len());
        let mut insts = Vec::new();
        let mut inst_spans = Vec::new();

        for (b_idx, b_insts) in self.block_insts.into_iter().enumerate() {
            let start = insts.len() as u32;
            block_offsets.push(start as usize);
            let len = b_insts.len() as u32;
            self.blocks[b_idx].inst_start = start;
            self.blocks[b_idx].inst_len = len;
            for (inst, span) in b_insts {
                insts.push(inst);
                inst_spans.push(span);
            }
        }

        for (cs_idx, blk, local_off) in self.call_locs {
            if let Some(&base) = block_offsets.get(blk as usize) {
                self.call_sites[cs_idx].inst_idx = (base + local_off) as u32;
                self.call_sites[cs_idx].block_idx = blk as u16;
            }
        }
        for (cs_idx, blk, local_off) in self.speculative_sink_locs {
            if let Some(&base) = block_offsets.get(blk as usize)
                && let Some(cs) = self.call_sites.get_mut(cs_idx)
            {
                cs.speculative_sink_insts.push((base + local_off) as u32);
            }
        }
        let mut const_strs = Vec::with_capacity(self.const_str_locs.len());
        for (blk, local_off, lit) in self.const_str_locs {
            if let Some(&base) = block_offsets.get(blk as usize) {
                const_strs.push(((base + local_off) as u32, lit));
            }
        }
        const_strs.sort_by_key(|(idx, _)| *idx);

        let num_vars = (self.next_var as u32).max(1);
        let num_params = self.param_names.len() as u32;

        let mut noreturn_blocks: Vec<u16> = self
            .noreturn_blocks
            .into_iter()
            .filter_map(|b| u16::try_from(b).ok())
            .collect();
        noreturn_blocks.sort_unstable();

        let mut trailing_only_nl_sinks = Vec::new();
        for (b_idx, local_idx, vars) in self.trailing_only_nl_sinks_by_block {
            if let Some(&base) = block_offsets.get(b_idx as usize) {
                let global_idx = (base + local_idx) as u32;
                for v in vars {
                    trailing_only_nl_sinks.push((global_idx, v));
                }
            }
        }
        trailing_only_nl_sinks.sort_unstable();
        trailing_only_nl_sinks.dedup();

        let func = LoweredFunction {
            func_id,
            file_id: self.file_id,
            name: self.name,
            qualified_name: self.qualified_name,
            class_name: self.class_name,
            start_byte: self.fn_span.0,
            end_byte: self.fn_span.1,
            param_names: self.param_names,
            param_vars: self.param_vars,
            num_params,
            num_vars,
            is_entrypoint: self.is_entrypoint,
            is_non_public: self.is_non_public,
            has_body: self.has_body,
            factory_returns: self.factory_returns,
            decorators: self.decorators,
            blocks: self.blocks,
            insts,
            inst_spans,
            const_strs,
            call_sites: self.call_sites,
            charset_masks: self.charset_masks,
            noreturn_blocks,
            guarded_dir_param_bits: self.guarded_dir_param_bits,
            returns_receiver_field: self.returns_receiver_field,
            trailing_only_nl_sinks,
        };
        (func, self.nested_functions, self.direct_findings)
    }
}

impl effects::EffectHost for FnBuilder<'_> {
    fn language(&self) -> &'static str {
        self.language
    }
    fn has_must_safe(&self, var: u16, flag: u64) -> bool {
        FnBuilder::has_must_safe(self, var, flag)
    }
    fn set_must_safe(&mut self, var: u16, flag: u64) {
        FnBuilder::set_must_safe(self, var, flag);
    }
    fn clear_must_safe(&mut self, var: u16, flag: u64) {
        FnBuilder::clear_must_safe(self, var, flag);
    }
    fn has_may_unsafe(&self, var: u16, flag: u64) -> bool {
        FnBuilder::has_may_unsafe(self, var, flag)
    }
    fn set_may_unsafe(&mut self, var: u16, flag: u64) {
        FnBuilder::set_may_unsafe(self, var, flag);
    }
    fn clear_may_unsafe(&mut self, var: u16, flag: u64) {
        FnBuilder::clear_may_unsafe(self, var, flag);
    }
    fn has_file_may_unsafe(&self, flag: u64) -> bool {
        (self.file_may_unsafe_flags & flag) != 0
    }
    fn set_file_may_unsafe(&mut self, flag: u64) {
        self.file_may_unsafe_flags |= flag;
    }
    fn clear_file_may_unsafe(&mut self, flag: u64) {
        self.file_may_unsafe_flags &= !flag;
    }
    fn insert_safe_named_template(&mut self, env_var: u16, name: String) {
        self.safe_named_templates
            .entry(env_var)
            .or_default()
            .insert(name);
    }
    fn remove_safe_named_template(&mut self, env_var: u16, name: &str) {
        if let Some(set) = self.safe_named_templates.get_mut(&env_var) {
            set.remove(name);
        }
    }
    fn clear_safe_named_templates(&mut self, env_var: u16) {
        self.safe_named_templates.remove(&env_var);
    }
    fn has_safe_named_template(&self, env_var: u16, name: &str) -> bool {
        self.safe_named_templates
            .get(&env_var)
            .is_some_and(|set| set.contains(name))
    }
    fn var_const_str(&self, var: u16) -> Option<&str> {
        self.var_const_str.get(&var).map(String::as_str)
    }
    fn var_list_items(&self, var: u16) -> Option<&[u16]> {
        self.var_list_items.get(&var).map(Vec::as_slice)
    }
    fn var_dict_entry_vars(&self, var: u16) -> Option<Vec<u16>> {
        self.var_dict_entries
            .get(&var)
            .map(|entries| entries.iter().map(|(_, v)| *v).collect())
    }
    fn var_resolved_type(&self, var: u16) -> Option<&str> {
        self.var_resolved_type.get(&var).map(String::as_str)
    }
    fn set_var_resolved_type(&mut self, var: u16, ty: String) {
        self.var_resolved_type.insert(var, ty);
    }
    fn wrapped_buffer_target(&self, var: u16) -> Option<u16> {
        self.wrapped_buffer_target.get(&var).copied()
    }
    fn lambda_for_var_or_arg(&self, var: u16, arg_text: Option<&str>) -> Option<String> {
        self.tmp_lambda_fn.get(&var).cloned().or_else(|| {
            arg_text.and_then(|t| {
                self.var_lambda_fn
                    .get(&normalize_var_name(self.language, t.trim()))
                    .cloned()
            })
        })
    }
    fn set_tmp_lambda_fn(&mut self, var: u16, lname: String) {
        self.tmp_lambda_fn.insert(var, lname);
    }
    fn emit_unknown_clean(&mut self, span: (u32, u32)) -> u16 {
        FnBuilder::emit_unknown_clean(self, span)
    }
    fn emit_copy(&mut self, src: u16, span: (u32, u32)) -> u16 {
        let dst = self.alloc_tmp();
        self.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: src,
                src2: 0,
                imm: 0,
            },
            span,
        );
        self.emit_copy_metadata(dst, src);
        dst
    }
    fn emit_merge_into(&mut self, dst: u16, src1: u16, src2: u16, span: (u32, u32)) {
        self.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst,
                src1,
                src2,
                imm: 0,
            },
            span,
        );
        self.emit_merge_metadata(dst, src1, src2);
    }
    fn emit_merge_new(&mut self, src1: u16, src2: u16, span: (u32, u32)) -> u16 {
        let dst = self.alloc_tmp();
        self.emit_merge_into(dst, src1, src2, span);
        dst
    }
    fn emit_sanitize(
        &mut self,
        src: u16,
        clear_mask: u64,
        charset: Option<MapleCharSet128>,
        span: (u32, u32),
    ) -> u16 {
        let san = self.alloc_tmp();
        self.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: san,
                src1: src,
                src2: 0,
                imm: clear_mask,
            },
            span,
        );
        self.emit_copy_metadata(san, src);
        let prev = self.var_sanitize_mask.get(&src).copied().unwrap_or(0);
        self.var_sanitize_mask.insert(san, prev | clear_mask);
        if let Some(cs) = charset {
            let mask_idx = self.intern_charset_mask(cs);
            self.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst: san,
                    src1: san,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
        }
        san
    }
    fn emit_typestate(&mut self, aux: u8, dst: u16, src1: u16, imm: u64, span: (u32, u32)) {
        self.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux,
                dst,
                src1,
                src2: 0,
                imm,
            },
            span,
        );
    }
    fn emit_sink(
        &mut self,
        rule_id: u32,
        hazard_mask: u64,
        secondary_lang: Option<&'static str>,
        var: u16,
        span: (u32, u32),
    ) {
        emit_sink_inst(self, rule_id, hazard_mask, secondary_lang, var, span);
    }
    fn emit_lifted_lambda_escape(&mut self, lname: &str, span: (u32, u32)) {
        let _ = emit_lifted_lambda_escape_call(self, lname, span);
    }
}

/// Emits unified Maple-3D guard instructions (`OP_GUARD_SANITIZE`, `OP_CHARSET_GUARD` with
/// optional derived-variable back-propagation across the full ancestor chain, and `OP_TYPESTATE(TS_OP_CLEAR)`).
pub(super) fn emit_guard_spec(fb: &mut FnBuilder<'_>, g: &GuardSpec, span: (u32, u32)) {
    // SOUNDNESS (Red-Team 3): A scheme-only variable (`s = url.scheme`) MUST NEVER propagate
    // `OP_GUARD_SANITIZE` or `OP_CHARSET_GUARD` back onto its full URL ancestor!
    let is_scheme_only = fb.url_scheme_vars.contains(&g.var_id);
    let ancestors = if is_scheme_only {
        Vec::new()
    } else {
        fb.collect_ancestor_vars(g.var_id, g.parent_var)
    };
    // Exact copy-alias equivalence class (`arg = data` with neither mutated since):
    // `val(peer) == val(g.var_id)` holds identically at this CFG point, so any predicate
    // proven on `g.var_id` holds identically on every live copy-alias peer!
    let copy_peers = if is_scheme_only {
        Vec::new()
    } else {
        fb.collect_copy_alias_peers(g.var_id)
    };
    let mut sanitize_targets = ancestors.clone();
    for &peer in &copy_peers {
        if !sanitize_targets.contains(&peer) {
            sanitize_targets.push(peer);
        }
    }
    if let Some(base_var) = g.remerge_base_var {
        let base_anc = fb.collect_ancestor_vars(base_var, None);
        sanitize_targets.retain(|&v| v != base_var && !base_anc.contains(&v));
    }
    if g.clear_mask != 0 {
        fb.emit(
            MapleInst {
                op: OP_GUARD_SANITIZE,
                aux: 0,
                dst: g.var_id,
                src1: g.var_id,
                src2: 0,
                imm: g.clear_mask,
            },
            span,
        );
        for &pvar in &sanitize_targets {
            fb.emit(
                MapleInst {
                    op: OP_GUARD_SANITIZE,
                    aux: 0,
                    dst: pvar,
                    src1: pvar,
                    src2: 0,
                    imm: g.clear_mask,
                },
                span,
            );
        }
        if let Some(base_var) = g.remerge_base_var {
            fb.path_confined_to_base.insert(g.var_id, base_var);
            for &pvar in &sanitize_targets {
                fb.path_confined_to_base.insert(pvar, base_var);
            }
            if let Some(&pidx) = fb.var_param_origin.get(&base_var).or_else(|| {
                fb.root_parent_var(base_var)
                    .and_then(|r| fb.var_param_origin.get(&r))
            }) {
                fb.guarded_dir_param_bits |= param_tag_bit(pidx);
            }
        }
    }
    if is_scheme_only
        && g.clear_mask != 0
        && let Some(pvar) = g.parent_var
    {
        // Scheme allowlist (`in_array($scheme, ['http', 'https'], true)`) proves the parent URL
        // carries a network scheme (NEVER clears `HAZ_SSRF`/`HAZ_REDIRECT`, only distinguishes
        // network URLs from local filesystem paths in dual-purpose APIs like PHP `file_get_contents`).
        fb.url_derived_vars.insert(pvar);
        for peer in fb.collect_copy_alias_peers(pvar) {
            fb.url_derived_vars.insert(peer);
        }
    }
    if let Some(cs) = g.charset_mask {
        let mask_idx = fb.intern_charset_mask(cs);
        // SOUNDNESS (Red-Team 3): NEVER back-propagate a URL component's `OP_CHARSET_GUARD`
        // (e.g. `url.hostname === "api.example.com"`) onto the full URL ancestor `u`!
        // `u` can still be `https://api.example.com/?q=<script>` or `;id`, so XSS/CMDi MUST stay active!
        // Note: exact `copy_peers` (`arg = data`) hold the EXACT same value as `g.var_id`, never a
        // URL component's full URL ancestor, so narrowing `copy_peers` is always exact.
        let suppress_ancestor_cs = fb.url_derived_vars.contains(&g.var_id)
            || fb.url_host_vars.contains(&g.var_id)
            || is_scheme_only;
        let mut cs_targets: Vec<u16> = if suppress_ancestor_cs {
            Vec::new()
        } else {
            ancestors.clone()
        };
        for &peer in &copy_peers {
            if !cs_targets.contains(&peer) {
                cs_targets.push(peer);
            }
        }
        if cs.contains_byte(b'\n') {
            if g.trailing_only_nl {
                fb.trailing_only_nl_vars.insert(g.var_id);
                for &tv in &cs_targets {
                    fb.trailing_only_nl_vars.insert(tv);
                }
            } else {
                fb.trailing_only_nl_vars.remove(&g.var_id);
                for &tv in &cs_targets {
                    fb.trailing_only_nl_vars.remove(&tv);
                }
            }
        }
        if let Some(&first_anc) = cs_targets.first() {
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_GUARD,
                    aux: 1,
                    dst: first_anc,
                    src1: g.var_id,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            for &extra_anc in &cs_targets[1..] {
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_GUARD,
                        aux: 0,
                        dst: 0,
                        src1: extra_anc,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
            }
        } else {
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_GUARD,
                    aux: 0,
                    dst: 0,
                    src1: g.var_id,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
        }
    }
    if g.clear_typestate != 0 {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CLEAR,
                dst: g.var_id,
                src1: 0,
                src2: 0,
                imm: g.clear_typestate,
            },
            span,
        );
    }
    if fb.language == "bash" {
        if g.bash_http_scheme_checked {
            fb.bash_url_scheme_checked.insert(g.var_id);
            for &peer in &copy_peers {
                fb.bash_url_scheme_checked.insert(peer);
            }
        }
        if let Some(cs) = g.charset_mask {
            if !cs.contains_byte(b'@') {
                fb.bash_url_no_at.insert(g.var_id);
                for &peer in &copy_peers {
                    fb.bash_url_no_at.insert(peer);
                }
            }
            // Bash RFC 3986 URL Origin Proof: when `_host` derived from `(_authority, $url)` matches
            // an anchored host allowlist with zero URL/whitespace/userinfo chars AND `_authority` is
            // proven `@`-free AND `$url` passed an anchored `^https?://` scheme check, clear
            // `HAZ_SSRF | HAZ_REDIRECT` on `$url` (and its live copy-alias peers)!
            if let Some(&(auth_v, url_v)) = fb.bash_url_host_auth.get(&g.var_id)
                && fb.bash_url_no_at.contains(&auth_v)
                && fb.bash_url_scheme_checked.contains(&url_v)
                && cs
                    .intersect(MapleCharSet128::from_bytes(b"@/\\:?# \t\r\n"))
                    .is_empty()
            {
                let mut url_targets = vec![url_v];
                for peer in fb.collect_copy_alias_peers(url_v) {
                    if !url_targets.contains(&peer) {
                        url_targets.push(peer);
                    }
                }
                for uv in url_targets {
                    fb.emit(
                        MapleInst {
                            op: OP_GUARD_SANITIZE,
                            aux: 0,
                            dst: uv,
                            src1: uv,
                            src2: 0,
                            imm: HAZ_SSRF | HAZ_REDIRECT,
                        },
                        span,
                    );
                }
            }
        }
    }
}

// -----------------------------------------------------------------------------
// C / C++ Systems Memory-Safety Helpers (ABI v3 Typestate + OP_INT_CHECK)
// -----------------------------------------------------------------------------

#[inline]
pub(super) fn is_c_or_cpp(lang: &str) -> bool {
    matches!(lang, "c" | "cpp")
}

#[inline]
pub(super) fn c_augment_source_mask(lang: &str, mask: u64) -> u64 {
    if is_c_or_cpp(lang) && (mask & maple_abi::ALL_SOURCE_BITS) != 0 {
        mask | HAZ_MEM_OOB
    } else {
        mask
    }
}

/// Emits C/C++ pointer dereference checks:
/// - `rule_id = 22` (`TS_MAYBE_NULL`) when `check_null` is true and `ptr_var` is not a fixed stack array.
/// - `rule_id = 23` (`TS_FREED`) unconditionally to catch intra- and inter-procedural Use-After-Free.
pub(super) fn emit_c_deref_checks(
    fb: &mut FnBuilder<'_>,
    ptr_var: u16,
    check_null: bool,
    span: (u32, u32),
) {
    if !is_c_or_cpp(fb.language) {
        return;
    }
    if check_null && !fb.stack_array_vars.contains(&ptr_var) {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 22,
                src1: ptr_var,
                src2: 0,
                imm: TS_MAYBE_NULL,
            },
            span,
        );
        // LLVM `dereferenceable` post-condition: after the first unguarded dereference, either
        // execution trapped on NULL (already reported above) or `ptr_var` is proven non-null
        // for subsequent dereferences along this path.
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CLEAR,
                dst: ptr_var,
                src1: 0,
                src2: 0,
                imm: TS_MAYBE_NULL,
            },
            span,
        );
    }
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_CHECK,
            dst: 23,
            src1: ptr_var,
            src2: 0,
            imm: TS_FREED,
        },
        span,
    );
}

/// Emits C/C++ deallocation checks & transitions (`free`, `std::free`, `delete`, `delete[]`):
/// 1. Check `TS_PTR_OFFSET` (`rule_id = 30`, CWE-761 Free of Offset Pointer)
/// 2. Check `TS_FREED` (`rule_id = 24`, CWE-415 Double-Free)
/// 3. Set `TS_FREED` (propagated inter-procedurally via ABI v3 `param_typestate_out`)
/// 4. Clear `TS_MAYBE_NULL | TS_ALLOCATED | TS_PTR_OFFSET`
pub(super) fn emit_c_free(fb: &mut FnBuilder<'_>, ptr_var: u16, span: (u32, u32)) {
    if !is_c_or_cpp(fb.language) {
        return;
    }
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_CHECK,
            dst: 30,
            src1: ptr_var,
            src2: 0,
            imm: TS_PTR_OFFSET,
        },
        span,
    );
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_CHECK,
            dst: 24,
            src1: ptr_var,
            src2: 0,
            imm: TS_FREED,
        },
        span,
    );
    // Sub-object free isolation: when freeing a pointer loaded from a struct field or array
    // slot (`p = u->field; free(p);`), strip `PARAM_TAG_MASK` BEFORE setting `TS_FREED` so
    // intra-procedural UAF/double-free on `p` still fires while NEVER poisoning `u`'s
    // inter-procedural `param_typestate_out`!
    if fb.loaded_field_vars.contains(&ptr_var) {
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: ptr_var,
                src1: ptr_var,
                src2: 0,
                imm: maple_abi::PARAM_TAG_MASK,
            },
            span,
        );
    }
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_SET,
            dst: ptr_var,
            src1: 0,
            src2: 0,
            imm: TS_FREED,
        },
        span,
    );
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_CLEAR,
            dst: ptr_var,
            src1: 0,
            src2: 0,
            imm: TS_MAYBE_NULL | TS_ALLOCATED | TS_PTR_OFFSET,
        },
        span,
    );
}

/// Emits hardware `OP_INT_CHECK(INT_CHECK_IN_BOUNDS)` for C/C++ array subscript accesses
/// (`rule_id = 26` for writes, `rule_id = 27` for reads), including ascending and descending
/// off-by-one `for` loop bounds.
pub(super) fn emit_c_subscript_bounds_check(
    fb: &mut FnBuilder<'_>,
    obj_var: u16,
    idx_var: u16,
    is_write: bool,
    span: (u32, u32),
) {
    if !is_c_or_cpp(fb.language) {
        return;
    }
    let Some(&(cap_var, cap)) = fb.var_buf_cap.get(&obj_var) else {
        return;
    };
    if let Some(&ub) = fb.var_nonneg_upper_bound.get(&idx_var)
        && ub >= 0
        && ub < cap
    {
        // Mathematically proven `0 <= idx_var <= ub < cap` (e.g., `atoi(data) & 7` on `arr[8]`):
        // clear `HAZ_MEM_OOB` and skip OOB check!
        fb.emit(
            MapleInst {
                op: OP_GUARD_SANITIZE,
                aux: 0,
                dst: idx_var,
                src1: idx_var,
                src2: 0,
                imm: HAZ_MEM_OOB,
            },
            span,
        );
        return;
    }
    let rule_id: u16 = if is_write { 26 } else { 27 };
    fb.emit(
        MapleInst {
            op: OP_INT_CHECK,
            aux: INT_CHECK_IN_BOUNDS,
            dst: rule_id,
            src1: idx_var,
            src2: cap_var,
            imm: HAZ_MEM_OOB,
        },
        span,
    );
    if let Some(&max_val) = fb.loop_var_max_const.get(&idx_var) {
        let max_var = fb.emit_const_int(max_val, span);
        fb.emit(
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: rule_id,
                src1: max_var,
                src2: cap_var,
                imm: HAZ_MEM_OOB,
            },
            span,
        );
    }
    if let Some(&min_val) = fb.loop_var_min_const.get(&idx_var)
        && min_val < 0
    {
        let min_var = fb.emit_const_int(min_val, span);
        fb.emit(
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: rule_id,
                src1: min_var,
                src2: cap_var,
                imm: HAZ_MEM_OOB,
            },
            span,
        );
    }
}

/// Evaluates `sizeof(buf)` and `sizeof(arr) / sizeof(arr[0])` (or `sizeof(arr) / sizeof(T)`)
/// to `buf`'s tracked constant element/byte capacity when `buf` is a tracked fixed buffer.
pub(super) fn try_eval_c_sizeof_buf_cap(fb: &FnBuilder<'_>, node: NodeRef<'_, '_>) -> Option<i64> {
    if !is_c_or_cpp(fb.language) {
        return None;
    }
    let raw = node_text(node).trim();
    // Handle `sizeof(arr) / sizeof(arr[0])` or `sizeof(arr) / sizeof(int)`
    let lhs_part = if let Some((l, r)) = raw.split_once('/') {
        if r.trim().starts_with("sizeof") {
            l.trim()
        } else {
            raw
        }
    } else {
        raw
    };
    let rest = lhs_part.strip_prefix("sizeof")?.trim();
    let inner = rest
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(rest)
        .trim();
    if is_simple_ident(inner) {
        let norm = normalize_var_name(fb.language, inner);
        if let Some(&vid) = fb.var_ids.get(&norm)
            && let Some(&(_, cap)) = fb
                .var_buf_byte_cap
                .get(&vid)
                .or_else(|| fb.var_buf_cap.get(&vid))
        {
            return Some(cap);
        }
    }
    None
}

/// Registers a fixed C/C++ stack array declarator (`char buf[N]`, `int arr[2 * 10000 + 3]`,
/// `char buf[] = "lit"`) into `fb.stack_array_vars` and `fb.var_buf_cap`, clearing `TS_MAYBE_NULL | TS_FREED`.
pub(super) fn try_register_c_stack_array(
    fb: &mut FnBuilder<'_>,
    decl_node: NodeRef<'_, '_>,
    init_node: Option<NodeRef<'_, '_>>,
    span: (u32, u32),
) -> Option<u16> {
    if !is_c_or_cpp(fb.language) {
        return None;
    }
    let decl_txt = node_text(decl_node).trim();
    let lb = decl_txt.find('[')?;
    let rb = decl_txt[lb + 1..].find(']').map(|off| lb + 1 + off)?;
    if decl_txt[..lb].contains('(') {
        return None;
    }
    let id_node = find_first(decl_node, is_ident_node)?;
    let arr_name = node_text(id_node).trim();
    if !is_simple_ident(arr_name) {
        return None;
    }
    let size_txt = decl_txt[lb + 1..rb].trim();
    let cap_opt = if !size_txt.is_empty() {
        eval_c_const_int_expr(fb, size_txt)
    } else if let Some(init) = init_node {
        let init_t = node_text(init).trim();
        if is_quoted_string_literal_text(init_t) {
            Some((unquote_string(init_t).len() + 1) as i64)
        } else if init_t.starts_with('{') && init_t.ends_with('}') {
            let inner = init_t[1..init_t.len() - 1].trim();
            if inner.is_empty() {
                None
            } else {
                Some(split_top_level_commas(inner).len() as i64)
            }
        } else {
            None
        }
    } else {
        None
    };

    let arr_var = fb.get_or_alloc_var(arr_name);
    fb.stack_array_vars.insert(arr_var);
    fb.maybe_null_vars.remove(&arr_var);
    fb.c_uninit_vars.remove(&arr_var);
    fb.loaded_field_vars.remove(&arr_var);
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_CLEAR,
            dst: arr_var,
            src1: 0,
            src2: 0,
            imm: TS_MAYBE_NULL | TS_FREED,
        },
        span,
    );
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_SET,
            dst: arr_var,
            src1: 0,
            src2: 0,
            imm: TS_FIXED_BUF,
        },
        span,
    );
    if let Some(cap) = cap_opt
        && cap > 0
    {
        let cap_var = fb.emit_const_int(cap, span);
        fb.var_buf_cap.insert(arr_var, (cap_var, cap));
        if let Some(elem_bytes) = c_decl_element_byte_size(decl_node) {
            let byte_cap = cap.saturating_mul(elem_bytes);
            let bcap_var = if byte_cap == cap {
                cap_var
            } else {
                fb.emit_const_int(byte_cap, span)
            };
            fb.var_buf_byte_cap.insert(arr_var, (bcap_var, byte_cap));
        }
    }
    Some(arr_var)
}

/// Determines the element size in bytes for a C/C++ stack array declaration (`T arr[N]`)
/// by inspecting the enclosing `declaration` type specifiers.
///
/// Returns `None` for aggregate/typedef element types (`struct`, `union`, user `typedef`s like
/// `CHAR64LONG16`) whose byte size is not known without full struct layout computation, so byte-count
/// writes (`memcpy`, `memmove`, `read`, `recv`) never falsely compare byte counts against element counts.
fn c_decl_element_byte_size(decl_node: NodeRef<'_, '_>) -> Option<i64> {
    let mut cur = decl_node;
    let mut decl_stmt = None;
    for _ in 0..8 {
        if let Some(p) = cur.parent() {
            if matches!(p.kind(), "declaration" | "local_declaration") {
                decl_stmt = Some(p);
                break;
            }
            cur = p;
        } else {
            break;
        }
    }
    let stmt = decl_stmt?;
    let full = node_text(stmt);
    let arr_txt = node_text(decl_node).trim();
    let prefix = full.split(arr_txt).next().unwrap_or("").trim();
    if prefix.is_empty() {
        return None;
    }
    // Pointer array (`T *arr[N]`) has pointer-sized elements.
    if prefix.contains('*') {
        return Some(8);
    }
    if prefix.contains("struct ") || prefix.contains("union ") {
        return None;
    }
    // Tokenize type specifiers, ignoring storage-class / cv-qualifiers.
    let mut saw_char = false;
    let mut saw_short = false;
    let mut saw_int = false;
    let mut saw_long = false;
    let mut saw_float = false;
    let mut saw_double = false;
    let mut saw_bool = false;
    let mut saw_signed_unsigned = false;
    let mut exact_bytes: Option<i64> = None;
    let mut saw_unknown_type = false;

    for raw_tok in prefix.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
        if raw_tok.is_empty() {
            continue;
        }
        match raw_tok {
            "const" | "volatile" | "restrict" | "static" | "register" | "auto" | "extern"
            | "inline" | "_Alignas" => {}
            "signed" | "unsigned" => saw_signed_unsigned = true,
            "char" => saw_char = true,
            "short" => saw_short = true,
            "int" => saw_int = true,
            "long" => saw_long = true,
            "float" => saw_float = true,
            "double" => saw_double = true,
            "bool" | "_Bool" => saw_bool = true,
            "int8_t" | "uint8_t" | "u_char" | "u_int8_t" => exact_bytes = Some(1),
            "int16_t" | "uint16_t" | "u_int16_t" => exact_bytes = Some(2),
            "int32_t" | "uint32_t" | "u_int32_t" | "wchar_t" | "char32_t" => exact_bytes = Some(4),
            "int64_t" | "uint64_t" | "u_int64_t" | "size_t" | "ssize_t" | "ptrdiff_t"
            | "intptr_t" | "uintptr_t" | "time_t" | "off_t" => exact_bytes = Some(8),
            _ => saw_unknown_type = true,
        }
    }
    if saw_unknown_type {
        return None;
    }
    if let Some(b) = exact_bytes {
        return Some(b);
    }
    if saw_char || saw_bool {
        Some(1)
    } else if saw_short {
        Some(2)
    } else if saw_double || saw_long {
        Some(8)
    } else if saw_float || saw_int || saw_signed_unsigned {
        Some(4)
    } else {
        None
    }
}

/// Extracts constant element/byte capacity from a C/C++ allocation size argument
/// (`malloc(N)`, `malloc(N * sizeof(T))`, `malloc(sizeof(T) * N)`).
pub(super) fn extract_c_alloc_cap(
    fb: &FnBuilder<'_>,
    arg_node: NodeRef<'_, '_>,
    arg_var: u16,
) -> Option<i64> {
    if let Some(&v) = fb.var_const_int.get(&arg_var)
        && v > 0
    {
        return Some(v);
    }
    if let Some(v) = eval_c_const_int_expr(fb, node_text(arg_node))
        && v > 0
    {
        return Some(v);
    }
    let unwrapped = unwrap_transparent_expr(arg_node);
    let kids: Vec<_> = unwrapped
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if kids.len() == 3 && node_text(kids[1]).trim() == "*" {
        let lt = node_text(kids[0]).trim();
        let rt = node_text(kids[2]).trim();
        if rt.starts_with("sizeof") {
            return resolve_const_int_node(fb, kids[0])
                .or_else(|| eval_c_const_int_expr(fb, lt))
                .filter(|&v| v > 0);
        }
        if lt.starts_with("sizeof") {
            return resolve_const_int_node(fb, kids[2])
                .or_else(|| eval_c_const_int_expr(fb, rt))
                .filter(|&v| v > 0);
        }
    }
    None
}

/// Extracts `(induction_var, max_reached_const)` for C/C++ ascending `for` loops of the form
/// `for (int i = 0; i < M; i++)` (`max = M - 1`) or `for (int i = 0; i <= M; i++)` (`max = M`).
pub(super) fn extract_c_for_loop_max_bound(
    fb: &FnBuilder<'_>,
    init_node: Option<NodeRef<'_, '_>>,
    cond_node: Option<NodeRef<'_, '_>>,
    update_node: Option<NodeRef<'_, '_>>,
) -> Option<(u16, i64)> {
    if !is_c_or_cpp(fb.language) {
        return None;
    }
    let cond = unwrap_transparent_expr(cond_node?);
    let kids: Vec<_> = cond
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if kids.len() != 3 {
        return None;
    }
    let op = node_text(kids[1]).trim();
    let (var_node, bound_node, is_strict) = match op {
        "<" => (kids[0], kids[2], true),
        "<=" => (kids[0], kids[2], false),
        ">" => (kids[2], kids[0], true),
        ">=" => (kids[2], kids[0], false),
        _ => return None,
    };
    let var_name = node_text(var_node).trim();
    if !is_simple_ident(var_name) {
        return None;
    }
    let norm = normalize_var_name(fb.language, var_name);
    let &i_var = fb.var_ids.get(&norm)?;

    // Verify induction variable starts at a known non-negative integer
    let init_ok = fb.var_const_int.get(&i_var).is_some_and(|&v| v >= 0)
        || init_node.is_some_and(|n| {
            node_text(n)
                .rsplit_once('=')
                .and_then(|(_, rhs)| eval_c_const_int_expr(fb, rhs.trim().trim_end_matches(';')))
                .is_some_and(|v| v >= 0)
        });
    if !init_ok {
        return None;
    }

    // Verify update increments `i` by +1 (`i++`, `++i`, `i += 1`, `i = i + 1`)
    let upd_compact: String = node_text(update_node?)
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    let is_inc = upd_compact == format!("{var_name}++")
        || upd_compact == format!("++{var_name}")
        || upd_compact == format!("{var_name}+=1")
        || upd_compact == format!("{var_name}={var_name}+1")
        || upd_compact == format!("{var_name}=1+{var_name}");
    if !is_inc {
        return None;
    }

    let bound_val = resolve_const_int_node(fb, bound_node)
        .or_else(|| try_eval_c_sizeof_buf_cap(fb, bound_node))
        .or_else(|| eval_c_const_int_expr(fb, node_text(bound_node)))?;
    let max_val = if is_strict {
        bound_val.checked_sub(1)?
    } else {
        bound_val
    };
    (max_val >= 0).then_some((i_var, max_val))
}

/// Extracts `(induction_var, min_reached_const, opt_max_const)` for C/C++ descending `for` loops
/// such as `for (int i = len - 1; i >= 0; --i)` (`min = 0`) or `for (int i = n; i > 0; i--)` (`min = 1`).
pub(super) fn extract_c_for_loop_desc_min_bound(
    fb: &FnBuilder<'_>,
    cond_node: Option<NodeRef<'_, '_>>,
    update_node: Option<NodeRef<'_, '_>>,
) -> Option<(u16, i64, Option<i64>)> {
    if !is_c_or_cpp(fb.language) {
        return None;
    }
    let cond = unwrap_transparent_expr(cond_node?);
    let kids: Vec<_> = cond
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if kids.len() != 3 {
        return None;
    }
    let op = node_text(kids[1]).trim();
    let (var_node, bound_node, is_strict) = match op {
        ">=" => (kids[0], kids[2], false),
        ">" => (kids[0], kids[2], true),
        "<=" => (kids[2], kids[0], false),
        "<" => (kids[2], kids[0], true),
        _ => return None,
    };
    let var_name = node_text(var_node).trim();
    if !is_simple_ident(var_name) {
        return None;
    }
    let norm = normalize_var_name(fb.language, var_name);
    let &i_var = fb.var_ids.get(&norm)?;

    let upd_compact: String = node_text(update_node?)
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    let is_dec = upd_compact == format!("{var_name}--")
        || upd_compact == format!("--{var_name}")
        || upd_compact == format!("{var_name}-=1")
        || upd_compact == format!("{var_name}={var_name}-1");
    if !is_dec {
        return None;
    }

    let bound_val = resolve_const_int_node(fb, bound_node)
        .or_else(|| eval_c_const_int_expr(fb, node_text(bound_node)))?;
    let min_val = if is_strict {
        bound_val.checked_add(1)?
    } else {
        bound_val
    };
    let opt_max = fb
        .var_const_int
        .get(&i_var)
        .copied()
        .filter(|&v| v >= min_val);
    Some((i_var, min_val, opt_max))
}

/// Returns 0-based destination-argument offsets (relative to the first arg after the format string)
/// for every unbounded `%s` or `%[...]` conversion specifier in a C `scanf`/`fscanf`/`sscanf` format.
pub(super) fn find_unbounded_scanf_s_arg_offsets(fmt: &str) -> Vec<usize> {
    let bytes = fmt.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut arg_off = 0usize;
    while i < bytes.len() {
        if bytes[i] != b'%' {
            i += 1;
            continue;
        }
        i += 1;
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'%' {
            i += 1;
            continue;
        }
        let mut suppressed = false;
        if bytes[i] == b'*' {
            suppressed = true;
            i += 1;
        }
        let mut has_width = false;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            has_width = true;
            i += 1;
        }
        // Optional POSIX length modifiers (`hh`, `h`, `l`, `ll`, `j`, `z`, `t`, `L`, `m`)
        while i < bytes.len() && matches!(bytes[i], b'h' | b'l' | b'j' | b'z' | b't' | b'L') {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let spec = bytes[i];
        i += 1;
        if spec == b'[' {
            // Skip scanset up to closing `]`
            if i < bytes.len() && bytes[i] == b'^' {
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b']' {
                i += 1;
            }
            while i < bytes.len() && bytes[i] != b']' {
                i += 1;
            }
            if i < bytes.len() {
                i += 1;
            }
        }
        if !suppressed {
            if matches!(spec, b's' | b'[') && !has_width {
                out.push(arg_off);
            }
            arg_off += 1;
        }
    }
    out
}

/// Clears `TS_FREED | TS_MAYBE_NULL | TS_ALLOCATED` and `c_uninit_vars` on any variable whose
/// address `&x` is passed as an argument to a C/C++ call (`swap(&a, &b)`, `strtol(s, &end, 10)`,
/// `asprintf(&buf, ...)`, `scanf("%d", &n)`), since the callee can reassign/initialize `x`.
pub(super) fn apply_c_addr_of_arg_clears(
    fb: &mut FnBuilder<'_>,
    arg_texts: &[String],
    span: (u32, u32),
) {
    if !is_c_or_cpp(fb.language) {
        return;
    }
    for atxt in arg_texts {
        let t = atxt.trim();
        if t.starts_with('&')
            && let Some(xname) = extract_out_param_var(t)
        {
            let norm = normalize_var_name(fb.language, &xname);
            if let Some(&x_var) = fb.var_ids.get(&norm) {
                fb.c_uninit_vars.remove(&x_var);
                fb.maybe_null_vars.remove(&x_var);
                fb.loaded_field_vars.remove(&x_var);
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: x_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_FREED | TS_MAYBE_NULL | TS_ALLOCATED,
                    },
                    span,
                );
            }
        }
    }
}

/// Parses C `printf`/`sprintf`/`snprintf` conversion specifiers in order, returning `true` for
/// numeric/hex/float/pointer specifiers (`%d`, `%ld`, `%u`, `%x`, `%X`, `%o`, `%f`, `%g`, `%p`)
/// and `false` for string/char specifiers (`%s`, `%c`).
pub(super) fn parse_c_printf_specifiers(fmt: &str) -> Vec<bool> {
    let bytes = fmt.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] != b'%' {
            i += 1;
            continue;
        }
        i += 1;
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'%' {
            i += 1;
            continue;
        }
        // Flags: `-`, `+`, ` `, `#`, `0`
        while i < bytes.len() && matches!(bytes[i], b'-' | b'+' | b' ' | b'#' | b'0') {
            i += 1;
        }
        // Optional width (including `*` dynamic width)
        if i < bytes.len() && bytes[i] == b'*' {
            out.push(true);
            i += 1;
        } else {
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
        }
        // Optional precision (including `.*`)
        if i < bytes.len() && bytes[i] == b'.' {
            i += 1;
            if i < bytes.len() && bytes[i] == b'*' {
                out.push(true);
                i += 1;
            } else {
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
        }
        // Length modifiers: `h`, `l`, `j`, `z`, `t`, `L`
        while i < bytes.len() && matches!(bytes[i], b'h' | b'l' | b'j' | b'z' | b't' | b'L') {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let spec = bytes[i];
        i += 1;
        let is_numeric = matches!(
            spec,
            b'd' | b'i'
                | b'u'
                | b'o'
                | b'x'
                | b'X'
                | b'f'
                | b'F'
                | b'e'
                | b'E'
                | b'g'
                | b'G'
                | b'a'
                | b'A'
                | b'p'
        );
        out.push(is_numeric);
    }
    out
}

/// High-precision C/C++ CWE-674 Uncontrolled Recursion check (`rule_id = 33`):
/// fires ONLY when a direct self-recursive function either:
/// 1. Has NO base-case branch (`if`/`switch`/ternary/short-circuit) guarding the self-call
///    (unconditional infinite self-recursion), OR
/// 2. Recurses with an argument that does not progress toward a base case (e.g. `f(n)` unchanged,
///    or `if (n > 0) f(n + 1)` moving away from zero).
///
/// Strictly zero-FP on standard factorial/fib/DFS/tree traversal with base cases like
/// `if (n <= 1) return 1;` / `if (n == 0) return 1;` / `if (!node) return;`.
pub(super) fn check_c_uncontrolled_recursion(
    fb: &mut FnBuilder<'_>,
    fn_name: &str,
    params: &[(String, String)],
    body: NodeRef<'_, '_>,
) {
    if !is_c_or_cpp(fb.language) || fn_name == "main" || fn_name.starts_with('<') {
        return;
    }
    // Find all direct self-calls `fn_name(...)` in `body`
    let mut self_calls: Vec<(NodeRef<'_, '_>, Vec<String>)> = Vec::new();
    let mut has_base_case_guard = false;
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        if is_if_node(cur) || is_switch_node(cur) {
            let ct = node_text(cur);
            if ct.contains("return") || ct.contains("exit(") || ct.contains(fn_name) {
                has_base_case_guard = true;
            }
        }
        if cur.kind().contains("conditional") && node_text(cur).contains('?') {
            has_base_case_guard = true;
        }
        if let Some(parts) = decompose_call(cur)
            && parts.callee_raw.trim() == fn_name
        {
            let args: Vec<String> = parts
                .args
                .iter()
                .map(|a| node_text(*a).trim().to_string())
                .collect();
            self_calls.push((cur, args));
        }
        push_children_rev(&mut stack, cur);
    }
    if self_calls.is_empty() {
        return;
    }
    // Case 1: Unconditional self-recursion (no base-case `if`/`switch`/ternary anywhere in body)
    if !has_base_case_guard {
        let (call_node, _) = self_calls[0];
        fb.push_direct(
            33,
            node_span(call_node),
            format!("Uncontrolled recursion: `{fn_name}` calls itself unconditionally with no base-case exit."),
            node_text(call_node),
        );
        return;
    }
    // Case 2: Self-call with identical unmodified parameter `f(n)` when there is only 1 param
    // and no mutation of `n` before the call (e.g. `void f(int n) { if (n > 0) f(n); }`)
    if params.len() == 1 {
        let pname = &params[0].0;
        let body_txt = node_text(body);
        let param_mutated = body_txt.contains(&format!("{pname}--"))
            || body_txt.contains(&format!("--{pname}"))
            || body_txt.contains(&format!("{pname}++"))
            || body_txt.contains(&format!("++{pname}"))
            || body_txt.contains(&format!("{pname} -="))
            || body_txt.contains(&format!("{pname} +="))
            || body_txt.contains(&format!("{pname} ="));
        if !param_mutated {
            for (call_node, args) in &self_calls {
                if args.len() == 1 {
                    let a0 = args[0].trim();
                    if a0 == pname {
                        fb.push_direct(
                            33,
                            node_span(*call_node),
                            format!("Uncontrolled recursion: `{fn_name}` recurses with unmodified argument `{pname}`."),
                            node_text(*call_node),
                        );
                        return;
                    }
                    // Divergent recursion: `if (n > 0) f(n + 1)` (guard requires `> 0` / `>= 0` but arg increments!)
                    let a0_compact: String = a0.chars().filter(|c| !c.is_whitespace()).collect();
                    if (a0_compact == format!("{pname}+1") || a0_compact == format!("1+{pname}"))
                        && (body_txt.contains(&format!("{pname} > 0"))
                            || body_txt.contains(&format!("{pname} >= 0"))
                            || body_txt.contains(&format!("{pname}>0"))
                            || body_txt.contains(&format!("{pname}>=0")))
                        && !body_txt.contains('<')
                    {
                        fb.push_direct(
                            33,
                            node_span(*call_node),
                            format!("Uncontrolled recursion: `{fn_name}` increments `{pname}` away from its zero base case."),
                            node_text(*call_node),
                        );
                        return;
                    }
                }
            }
        }
    }
}

/// Emits CWE-401 Memory Leak checks (`rule_id = 29`, `TS_ALLOCATED`) for every local heap-allocated
/// variable in `fb.heap_alloc_vars` except `exempt_var` (and its root parent / return expr vars).
pub(super) fn emit_c_memory_leak_checks(
    fb: &mut FnBuilder<'_>,
    exempt_var: Option<u16>,
    exempt_expr_text: Option<&str>,
    span: (u32, u32),
) {
    if !is_c_or_cpp(fb.language) || fb.heap_alloc_vars.is_empty() {
        return;
    }
    let exempt_root = exempt_var.and_then(|v| fb.root_parent_var(v));
    // Collect deterministic sorted list of local named heap-allocated variables
    // (only check named local variables in `fb.var_ids`, NOT ephemeral call temporaries that were
    // already transferred into a named variable via `OP_COPY`!).
    let mut local_named: Vec<(u16, String)> = fb
        .var_ids
        .iter()
        .filter_map(|(name, &vid)| {
            if fb.heap_alloc_vars.contains(&vid)
                && !fb.param_names.iter().any(|p| p == name)
                && (!fb.file_ctx.file_global_vars.contains(name) || fb.var_types.contains_key(name))
            {
                Some((vid, name.clone()))
            } else {
                None
            }
        })
        .collect();
    local_named.sort_by_key(|(vid, _)| *vid);

    for (vid, vname) in local_named {
        if Some(vid) == exempt_var || Some(vid) == exempt_root {
            continue;
        }
        if let Some(et) = exempt_expr_text
            && et.contains(vname.as_str())
        {
            continue;
        }
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 29,
                src1: vid,
                src2: 0,
                imm: TS_ALLOCATED,
            },
            span,
        );
    }
}

pub(super) fn emit_sink_inst(
    fb: &mut FnBuilder<'_>,
    rule_id: u32,
    hazard_mask: u64,
    _secondary_lang: Option<&'static str>,
    arg_var: u16,
    span: (u32, u32),
) -> (u32, usize) {
    if fb.suppress_sinks {
        return fb.emit(
            MapleInst {
                op: OP_NOP,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            span,
        );
    }
    // Hardware CharSet128 breakout verification:
    // For Header Injection (12), intersect with `{\r, \n}` so URL-encoded / CRLF-scrubbed values
    // (e.g. `Set-Cookie` headers) are proven safe directly in assembly!
    // (XPathI rule 9 and CodeI rule 10 are verified on demand in `engine.rs` via `eval_symbolic_string`.)
    let sink_var = if rule_id == 12 {
        let crlf_cs = MapleCharSet128::from_bytes(b"\r\n");
        let mask_idx = fb.intern_charset_mask(crlf_cs);
        let checked = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst: checked,
                src1: arg_var,
                src2: 0,
                imm: mask_idx,
            },
            span,
        );
        fb.emit_copy_metadata(checked, arg_var);
        checked
    } else {
        arg_var
    };

    if (hazard_mask & HAZ_PATH) != 0
        && let Some(&base_var) = fb.path_confined_to_base.get(&sink_var)
    {
        fb.emit(
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: rule_id as u16,
                src1: base_var,
                src2: 0,
                imm: hazard_mask,
            },
            span,
        );
    }

    fb.emit(
        MapleInst {
            op: OP_SINK,
            aux: 0,
            dst: rule_id as u16,
            src1: sink_var,
            src2: 0,
            imm: hazard_mask,
        },
        span,
    )
}
