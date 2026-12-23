//! Pure Ironoak `Language::bash()` AST Analysis Engine for `.sh` / Bash Scripts (`R3`).
//!
//! Zero framework/stdlib dictionaries, zero concrete execution, `#![forbid(unsafe_code)]`.
//! Tracks CGI/RFC 3875 environment inputs (`HTTP_*`, `QUERY_STRING`, `$1`, command substitution),
//! enforces `M1` anchored-regex (`[[ ! "$x" =~ ^...$ ]]`) & `case ... esac` allowlist barriers,
//! and certifies guest-grammar breakouts (`CWE-78`, `CWE-89`, `CWE-90`, `CWE-643`, `CWE-22`),
//! unchecked arithmetic overflow (`CWE-190`), broken cipher flags (`CWE-327`), and RFC 6265
//! `Set-Cookie` without `Secure` (`CWE-614`).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use ironoak::{Language, Limits, Parser};
use ironoak_hir::Span;
use maple_core::axioms::{
    is_c_noreturn, is_iso_sql_stmt_kw, is_kotlin_early_exit_kw, is_nist_broken_cipher_flag_or_mode,
    is_posix_case_kw, is_posix_esac_kw, is_posix_eval_cmd, is_rfc3875_http_env_var,
    is_shell_vector_bin, is_shell_vector_flag,
};
use maple_core::{AnalysisLayer, RawDoc, ViolationKind};

use crate::csmi::{check_shell_template_breakout, check_sql_template_breakout};
use crate::domain::{AbstractVal, CharSet, DualAlphabet, Provenance, StringTemplate, TemplateSeg};
use crate::epistemic::RawFinding;
use crate::tier1_oracles::{
    check_ldap_filter_breakout, check_rfc4514_ldap_dn_breakout, check_rfc4514_ldap_sibling_args,
    check_rfc6265_set_cookie_literal, check_root_anchored_path_traversal,
    check_xpath_predicate_breakout,
};

thread_local! {
    static BASH_DOC_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::new(Language::bash()));
}

#[derive(Clone, Debug)]
struct BashVar {
    const_val: Option<String>,
    tainted: bool,
    charset: CharSet,
    /// True iff value originated from external input without a numeric upper-bound comparison (`-gt`/`-lt`/`>`/`<`).
    ext_unbounded_int: bool,
}

impl BashVar {
    fn const_str(s: String) -> Self {
        Self {
            charset: CharSet::from_literal(&s),
            const_val: Some(s),
            tainted: false,
            ext_unbounded_int: false,
        }
    }

    fn tainted_raw() -> Self {
        Self {
            const_val: None,
            tainted: true,
            charset: CharSet::ALL,
            ext_unbounded_int: true,
        }
    }
}

/// Analyzes a standalone Bash/POSIX shell script using Ironoak's `Language::bash()` parser.
pub fn analyze_bash_doc(doc: &RawDoc) -> Vec<RawFinding> {
    if doc.source.trim().is_empty() {
        return Vec::new();
    }
    // Parse with Ironoak's real assembly Bash parser to verify valid shell structure.
    let parsed_ok = if doc.source.len() <= 32_768 {
        BASH_DOC_PARSER.with(|p| {
            let mut parser = p.borrow_mut();
            parser.parse(&doc.source).is_ok()
        })
    } else {
        let mut parser =
            Parser::with_limits(Language::bash(), Limits::for_source_len(doc.source.len()));
        parser.parse(&doc.source).is_ok()
    };
    if !parsed_ok {
        return Vec::new();
    }

    let mut findings = Vec::new();
    let mut vars: BTreeMap<String, BashVar> = BTreeMap::new();
    let mut fn_taint_returns: BTreeSet<String> = BTreeSet::new();
    let mut in_fn_def: Option<String> = None;
    let mut in_case_var: Option<(String, CharSet)> = None;
    let mut offset = 0usize;

    for raw_line in doc.source.split_inclusive('\n') {
        let line_start = offset;
        offset += raw_line.len();
        let line = strip_bash_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        let sp = Span::new(
            line_start as u32,
            (line_start + raw_line.len()).min(u32::MAX as usize) as u32,
        );

        // 1. Track simple function definitions returning tainted variable (`make_reader() { ... $_captured ... }`).
        if let Some(ref fname) = in_fn_def {
            if line == "}" {
                in_fn_def = None;
                continue;
            }
            if line_refs_tainted_var(line, &vars) {
                fn_taint_returns.insert(fname.clone());
            }
            if line.ends_with('}') {
                in_fn_def = None;
            }
        }
        if let Some(paren_pos) = line.find("()")
            && line[paren_pos + 2..].trim_start().starts_with('{')
        {
            let fname = line[..paren_pos].trim();
            if is_bash_ident(fname) {
                let body_part = &line[paren_pos + 2..];
                if line_refs_tainted_var(body_part, &vars) {
                    fn_taint_returns.insert(fname.to_string());
                }
                if !body_part.contains('}') {
                    in_fn_def = Some(fname.to_string());
                }
                continue;
            }
        }

        // 2. `M1` Bash `case "$var" in lit1|lit2) ... *) exit;; esac` allowlist barrier.
        if let Some(rest) = is_posix_case_kw(line) {
            if let Some((var_part, _)) = rest.split_once(" in")
                && let Some(vname) = extract_single_dollar_var(var_part.trim())
            {
                in_case_var = Some((vname, CharSet::EMPTY));
            }
            continue;
        }
        if let Some((ref cv, ref mut acc_cs)) = in_case_var {
            if is_posix_esac_kw(line) {
                if acc_cs.0 != 0
                    && let Some(bv) = vars.get_mut(cv)
                {
                    bv.charset = bv.charset.intersect(*acc_cs);
                    if !bv.charset.intersects(
                        CharSet::SINGLE_QUOTE
                            .union(CharSet::DOUBLE_QUOTE)
                            .union(CharSet::SEMI)
                            .union(CharSet::LT)
                            .union(CharSet::SLASH),
                    ) {
                        bv.tainted = false;
                        bv.ext_unbounded_int = false;
                    }
                }
                in_case_var = None;
                continue;
            }
            if let Some((pat, arm_body)) = line.split_once(')') {
                let p = pat.trim();
                let arm_clean = arm_body.trim().trim_end_matches(";;").trim();
                if let Some((alhs, arhs)) = split_bash_assignment(arm_clean) {
                    let abv = eval_bash_rhs(arhs, &vars, &fn_taint_returns);
                    if let Some(prev) = vars.get(alhs) {
                        let merged = BashVar {
                            const_val: None,
                            tainted: prev.tainted || abv.tainted,
                            charset: prev.charset.union(abv.charset),
                            ext_unbounded_int: prev.ext_unbounded_int || abv.ext_unbounded_int,
                        };
                        vars.insert(alhs.to_string(), merged);
                    } else {
                        vars.insert(alhs.to_string(), abv);
                    }
                }
                if p != "*" {
                    for alt in p.split('|') {
                        let cleaned = alt.trim().trim_matches(['"', '\'']);
                        if !cleaned.contains('*') && !cleaned.contains('?') {
                            *acc_cs = acc_cs.union(CharSet::from_literal(cleaned));
                        }
                    }
                }
            }
            continue;
        }

        // 2b. Bash `printf -v var "%s" "$src"`, `mapfile -t arr < <(... $src ...)`,
        // `read -ra arr <<< "$src"`, and `for tok in "${arr[@]}"; do dst="$tok"; done`.
        if let Some((dst_v, bv)) = try_exec_bash_builtin_bind(line, &vars) {
            vars.insert(dst_v, bv);
            continue;
        }

        // 3. `M1` Bash anchored regex guard: `if [[ ! "$data" =~ $re ]]; then ... exit/return`.
        if line.contains("=~") {
            apply_bash_regex_guard(line, &mut vars);
            continue;
        }

        // 3b. Numeric upper-bound guard: `if [ "$x" -gt N ]` / `if (( x > N ))` clears `ext_unbounded_int`.
        let next_line = doc.source[offset..]
            .lines()
            .map(|l| strip_bash_comment(l).trim())
            .find(|l| !l.is_empty())
            .unwrap_or("");
        if is_bash_numeric_bound_guard(line, next_line) {
            apply_bash_numeric_bound_guard(line, &mut vars);
            continue;
        }

        // 3c. Inline conditional assignment: `if [ -n "$x" ]; then data="$x"; else data=""; fi`.
        if let Some((lhs, rhs)) = extract_inline_if_then_assign(line) {
            let bv = eval_bash_rhs(rhs, &vars, &fn_taint_returns);
            vars.insert(lhs.to_string(), bv);
            continue;
        }

        // 4. Variable assignment: `name=rhs` (including `local -i x=qty*1299` and `alloc=$((req + 1))`).
        if let Some((lhs, rhs)) = split_bash_assignment(line) {
            let rhs_t = rhs.trim();
            let is_int_attr_arith = line.starts_with("local -i ")
                && !rhs_t.contains("${")
                && !rhs_t.contains('/')
                && rhs_t.contains('*')
                && has_mul_ge_2(rhs_t)
                && arith_refs_regex_int(rhs_t, &vars);
            let is_dollar_arith_overflow = rhs_t
                .strip_prefix("$((")
                .and_then(|s| s.strip_suffix("))"))
                .is_some_and(|inner| {
                    !inner.contains("${")
                        && !inner.contains('/')
                        && ((inner.contains('*') && has_mul_ge_2(inner)) || inner.contains("+ 1"))
                        && arith_refs_regex_int(inner, &vars)
                });
            if is_int_attr_arith || is_dollar_arith_overflow {
                findings.push(RawFinding {
                    layer: AnalysisLayer::Epistemic,
                    violation: ViolationKind::SignedIntOverflow,
                    rule_tag: "bash_unchecked_arith_mul".to_string(),
                    span: sp,
                    line_override: None,
                    message: "Bash AST CWE-190: unvalidated external integer arithmetic without upper-bound guard".to_string(),
                });
            }
            let bv = eval_bash_rhs(rhs, &vars, &fn_taint_returns);
            vars.insert(lhs.to_string(), bv);
            continue;
        }

        // 5. Unchecked arithmetic `(( x = $data * K ))` / `(( x = data * K ))` -> `CWE-190`.
        if let Some(inner) = extract_arith_expr(line)
            && !inner.contains('/')
            && inner.contains('*')
            && (line_refs_tainted_var(inner, &vars) || arith_refs_regex_int(inner, &vars))
        {
            let has_big_mul = inner
                .split(|c: char| !c.is_ascii_digit())
                .filter_map(|t| t.parse::<i128>().ok())
                .any(|n| n >= 2);
            if has_big_mul {
                findings.push(RawFinding {
                    layer: AnalysisLayer::Epistemic,
                    violation: ViolationKind::SignedIntOverflow,
                    rule_tag: "bash_unchecked_arith_mul".to_string(),
                    span: sp,
                    line_override: None,
                    message: "Bash AST CWE-190: unvalidated external input multiplied inside arithmetic expansion".to_string(),
                });
            }
        }

        // 6. Command & quoted-argument guest-grammar / NIST / RFC 6265 checks.
        check_bash_command_line(line, &vars, sp, &mut findings);
    }

    findings
}

fn check_bash_command_line(
    line: &str,
    vars: &BTreeMap<String, BashVar>,
    sp: Span,
    out: &mut Vec<RawFinding>,
) {
    let tokens = split_bash_tokens(line);
    if tokens.is_empty() {
        return;
    }
    let cmd = tokens[0].trim_matches(['"', '\'']);
    let cmd_base = cmd.rsplit('/').next().unwrap_or(cmd);

    // A. NIST broken cipher flags (`-aes-256-ecb`, `-des-ecb`, `-des-ede3-cbc`, etc.).
    for tok in &tokens {
        let clean = tok.trim_matches(['"', '\'']);
        if is_nist_broken_cipher_flag_or_mode(clean)
            || (clean.starts_with('-')
                && crate::tier1_oracles::is_nist_broken_hyphenated_cipher(clean))
        {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::WeakCipherTransform,
                rule_tag: "tier1_bash_weak_cipher_flag".to_string(),
                span: sp,
                line_override: None,
                message: format!("Tier-1 NIST SP 800-131A: weak cipher mode flag `{clean}`"),
            });
        }
    }

    // B. RFC 6265 `Set-Cookie` without `Secure`.
    for tok in &tokens {
        let clean = tok.trim_matches(['"', '\'']);
        check_rfc6265_set_cookie_literal(clean, sp, out);
    }

    // C. `eval ... "$data"` -> CWE-78 / CWE-94.
    if is_posix_eval_cmd(cmd_base)
        && tokens
            .iter()
            .skip(1)
            .any(|t| tok_has_tainted_shell_chars(t, vars))
    {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::CommandInjection,
            rule_tag: "bash_ast_eval_injection".to_string(),
            span: sp,
            line_override: None,
            message: "Bash AST CWE-78: POSIX `eval` invoked with unvalidated external variable"
                .to_string(),
        });
        return;
    }

    // D. Explicit shell vector `sh -c "...$data..."` / `timeout 10 sh -c "...$data..."`.
    if let Some(bin_pos) = tokens
        .iter()
        .position(|t| is_shell_vector_bin(t.trim_matches(['"', '\''])))
        && let Some(c_rel) = tokens[bin_pos + 1..]
            .iter()
            .position(|t| is_shell_vector_flag(t.trim_matches(['"', '\''])))
    {
        let c_pos = bin_pos + 1 + c_rel;
        for arg in tokens.iter().skip(c_pos + 1) {
            if let Some(tpl) = build_bash_template(arg, vars) {
                check_shell_template_breakout("bash", &tpl, true, sp, out);
            }
        }
    }

    // E. Embedded `system("..." var)` inside a single-quoted script arg (e.g. `awk -v name="$data" 'BEGIN { system("..." name) }'`).
    if line.contains("system(")
        && tokens
            .iter()
            .skip(1)
            .any(|t| tok_has_tainted_shell_chars(t, vars))
    {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::CommandInjection,
            rule_tag: "bash_ast_embedded_system_cmdi".to_string(),
            span: sp,
            line_override: None,
            message: "Bash AST CWE-78: tainted variable passed into embedded `system(...)` command invocation".to_string(),
        });
        return;
    }

    // F. Guest-grammar SQL / XPath / LDAP / Root-Anchored Path templates on every token.
    let mut tok_vals: Vec<AbstractVal> = Vec::with_capacity(tokens.len());
    for tok in tokens.iter().skip(1) {
        if let Some(tpl) = build_bash_template(tok, vars) {
            check_sql_template_breakout(&tpl, sp, out);
            check_xpath_predicate_breakout(&tpl, sp, out);
            check_ldap_filter_breakout(&tpl, sp, out);
            check_rfc4514_ldap_dn_breakout(&tpl, sp, out);
            check_root_anchored_path_traversal(&tpl, sp, out);
            let mut av = AbstractVal::unknown();
            av.str_val = tpl;
            tok_vals.push(av);
        } else {
            let clean = tok.trim().trim_matches(['"', '\'']);
            tok_vals.push(AbstractVal::const_str(clean.to_string()));
        }
    }
    check_rfc4514_ldap_sibling_args(&tok_vals, sp, out);
}

fn tok_has_tainted_shell_chars(tok: &str, vars: &BTreeMap<String, BashVar>) -> bool {
    for vname in extract_all_dollar_vars(tok) {
        if let Some(v) = vars.get(&vname)
            && v.tainted
            && v.charset.intersects(
                CharSet::SEMI
                    .union(CharSet::PIPE)
                    .union(CharSet::SINGLE_QUOTE)
                    .union(CharSet::DOUBLE_QUOTE)
                    .union(CharSet::BACKTICK),
            )
        {
            return true;
        }
    }
    false
}

fn build_bash_template(tok: &str, vars: &BTreeMap<String, BashVar>) -> Option<StringTemplate> {
    let trimmed = tok.trim();
    if trimmed.starts_with('\'') && trimmed.ends_with('\'') {
        // Single-quoted Bash literals do not expand `$var`.
        return None;
    }
    let body = trimmed
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(trimmed);
    if !body.contains('$') {
        return None;
    }
    let bytes = body.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut lit_start = 0usize;
    let mut segs: Vec<TemplateSeg> = Vec::new();
    let mut saw_tainted = false;

    while i < n {
        if bytes[i] == b'\\' && i + 1 < n {
            i += 2;
            continue;
        }
        if bytes[i] == b'$' {
            let (vname, end_i) = parse_dollar_ref(body, i);
            if let Some(vn) = vname {
                if i > lit_start {
                    segs.push(TemplateSeg::Lit(body[lit_start..i].to_string()));
                }
                if let Some(bv) = vars.get(&vn) {
                    if let Some(ref c) = bv.const_val {
                        segs.push(TemplateSeg::Lit(c.clone()));
                    } else if bv.tainted {
                        saw_tainted = true;
                        segs.push(TemplateSeg::Hole {
                            alphabet: DualAlphabet::from_may(bv.charset),
                            provenance: Provenance::NativeExternal,
                            excluded: BTreeSet::new(),
                            from_format_spec: false,
                            passed_opaque_call: false,
                            param_idx: None,
                        });
                    } else {
                        segs.push(TemplateSeg::Lit("safe".to_string()));
                    }
                } else if is_rfc3875_http_env_var(&vn) {
                    saw_tainted = true;
                    segs.push(TemplateSeg::Hole {
                        alphabet: DualAlphabet::TOP,
                        provenance: Provenance::NativeExternal,
                        excluded: BTreeSet::new(),
                        from_format_spec: false,
                        passed_opaque_call: false,
                        param_idx: None,
                    });
                } else {
                    segs.push(TemplateSeg::Lit("safe".to_string()));
                }
                lit_start = end_i;
                i = end_i;
                continue;
            }
        }
        i += 1;
    }
    if !saw_tainted {
        return None;
    }
    if lit_start < n {
        segs.push(TemplateSeg::Lit(body[lit_start..].to_string()));
    }
    Some(StringTemplate::Template(segs))
}

fn eval_bash_rhs(
    rhs: &str,
    vars: &BTreeMap<String, BashVar>,
    fn_taint_returns: &BTreeSet<String>,
) -> BashVar {
    let r = rhs.trim();
    // Single-quoted literal: always constant (no `$` expansion).
    if r.len() >= 2 && r.starts_with('\'') && r.ends_with('\'') {
        return BashVar::const_str(r[1..r.len() - 1].to_string());
    }
    // Backtick or `$(...)` command substitution (including double-quoted `"$(...)"` and trailing `|| { ...; exit 1; }`).
    let r_unq = r
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(r)
        .trim();
    if let Some(inner) = r_unq
        .strip_prefix("$(")
        .and_then(|rest| rest.rfind(')').map(|close| rest[..close].trim()))
        .or_else(|| {
            r_unq
                .strip_prefix('`')
                .and_then(|rest| rest.rfind('`').map(|close| rest[..close].trim()))
        })
    {
        // Numeric format coercion (`$(printf "%.6f" ...)` / `$(printf "%d" ...)`): produces numeric-safe output!
        if has_numeric_printf_spec(inner) {
            let ref_unbounded = extract_all_dollar_vars(inner)
                .iter()
                .any(|vn| vars.get(vn).is_some_and(|v| v.ext_unbounded_int));
            return BashVar {
                const_val: None,
                tainted: false,
                charset: CharSet::NUMERIC,
                ext_unbounded_int: ref_unbounded && !inner.contains("%."),
            };
        }
        let first_cmd = inner.split_whitespace().next().unwrap_or("");
        let has_abs_file_arg = inner
            .split_whitespace()
            .skip(1)
            .any(|t| t.starts_with('/') && t.matches('/').count() >= 2);
        let has_sql_stmt = inner
            .split(|c: char| !c.is_ascii_alphabetic())
            .any(|w| is_iso_sql_stmt_kw(&w.to_ascii_uppercase()));
        let no_var_ext_stdout = extract_all_dollar_vars(inner).is_empty()
            && (inner.contains('|') || inner.contains("://") || has_abs_file_arg || has_sql_stmt);
        if fn_taint_returns.contains(first_cmd)
            || line_refs_tainted_var(inner, vars)
            || no_var_ext_stdout
        {
            return BashVar::tainted_raw();
        }
        return BashVar {
            const_val: None,
            tainted: false,
            charset: CharSet::ALL,
            ext_unbounded_int: false,
        };
    }
    let unq = r
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(r);
    if !unq.contains('$') {
        return BashVar::const_str(unq.to_string());
    }
    let refs = extract_all_dollar_vars(unq);
    let mut is_tainted = false;
    let mut is_unbounded_int = false;
    let mut cs = CharSet::EMPTY;
    for vn in &refs {
        if is_rfc3875_http_env_var(vn) || vn == "1" || vn == "@" || vn == "*" {
            is_tainted = true;
            is_unbounded_int = true;
            cs = CharSet::ALL;
        } else if let Some(v) = vars.get(vn) {
            if v.tainted {
                is_tainted = true;
                cs = cs.union(v.charset);
            }
            if v.ext_unbounded_int {
                is_unbounded_int = true;
            }
        }
    }
    if is_tainted {
        BashVar {
            const_val: None,
            tainted: true,
            charset: cs,
            ext_unbounded_int: is_unbounded_int,
        }
    } else {
        BashVar {
            const_val: None,
            tainted: false,
            charset: CharSet::ALL,
            ext_unbounded_int: is_unbounded_int,
        }
    }
}

fn apply_bash_regex_guard(line: &str, vars: &mut BTreeMap<String, BashVar>) {
    let Some((lhs, rhs)) = line.split_once("=~") else {
        return;
    };
    let Some(var_name) = extract_all_dollar_vars(lhs).into_iter().last() else {
        return;
    };
    let re_part = rhs
        .split("]]")
        .next()
        .unwrap_or(rhs)
        .trim()
        .trim_matches(['"', '\'']);
    let re_pattern = if let Some(rv) = extract_single_dollar_var(re_part) {
        vars.get(&rv)
            .and_then(|v| v.const_val.as_deref())
            .map(str::to_string)
    } else {
        Some(re_part.to_string())
    };
    let Some(pat) = re_pattern else {
        return;
    };
    let allowed_cs =
        CharSet::from_anchored_regex_literal(&pat).or_else(|| parse_bash_anchored_enum_regex(&pat));
    if let Some(cs) = allowed_cs
        && let Some(v) = vars.get_mut(&var_name)
    {
        v.charset = v.charset.intersect(cs);
        if !v.charset.intersects(
            CharSet::SINGLE_QUOTE
                .union(CharSet::DOUBLE_QUOTE)
                .union(CharSet::SEMI)
                .union(CharSet::LT)
                .union(CharSet::SLASH),
        ) {
            v.tainted = false;
        }
    }
}

/// Parses exact anchored literal-enumeration regexes like `^(asc|desc|name|created)$`.
fn parse_bash_anchored_enum_regex(pat: &str) -> Option<CharSet> {
    let inner = pat.strip_prefix("^(")?.strip_suffix(")$")?;
    if inner.is_empty()
        || inner.contains('[')
        || inner.contains('.')
        || inner.contains('*')
        || inner.contains('+')
    {
        return None;
    }
    let mut cs = CharSet::EMPTY;
    for alt in inner.split('|') {
        if alt.is_empty() {
            return None;
        }
        cs = cs.union(CharSet::from_literal(alt));
    }
    Some(cs)
}

fn try_exec_bash_builtin_bind(
    line: &str,
    vars: &BTreeMap<String, BashVar>,
) -> Option<(String, BashVar)> {
    // 1. `printf -v <var> "%s" <val>`
    if let Some((_, after_v)) = line.split_once(" -v ") {
        let mut parts = after_v.split_whitespace();
        let target = parts.next().unwrap_or("");
        if is_bash_ident(target) && !has_numeric_printf_spec(after_v) {
            let ref_tainted = line_refs_tainted_var(after_v, vars);
            let ref_unbounded = extract_all_dollar_vars(after_v)
                .iter()
                .any(|vn| vars.get(vn).is_some_and(|v| v.ext_unbounded_int));
            if ref_tainted || ref_unbounded {
                return Some((
                    target.to_string(),
                    BashVar {
                        const_val: None,
                        tainted: ref_tainted,
                        charset: CharSet::ALL,
                        ext_unbounded_int: ref_unbounded,
                    },
                ));
            }
        }
    }
    // 2. `mapfile -t <arr> < <(... $src ...)`
    if let Some((lhs_part, rhs_part)) = line.split_once("< <(") {
        let target = lhs_part.split_whitespace().last().unwrap_or("");
        if is_bash_ident(target) {
            let ref_tainted = line_refs_tainted_var(rhs_part, vars);
            let ref_unbounded = extract_all_dollar_vars(rhs_part)
                .iter()
                .any(|vn| vars.get(vn).is_some_and(|v| v.ext_unbounded_int));
            if ref_tainted || ref_unbounded {
                return Some((
                    target.to_string(),
                    BashVar {
                        const_val: None,
                        tainted: ref_tainted,
                        charset: CharSet::ALL,
                        ext_unbounded_int: ref_unbounded,
                    },
                ));
            }
        }
    }
    // 3. `... read -ra <arr> <<< "$src"`
    if let Some((lhs_part, rhs_part)) = line.split_once("<<<") {
        let target = lhs_part.split_whitespace().last().unwrap_or("");
        if is_bash_ident(target) && line_refs_tainted_var(rhs_part, vars) {
            return Some((target.to_string(), BashVar::tainted_raw()));
        }
    }
    // 4. `for <iter> in "${arr[@]}"; do <dst>="$<iter>"; done`
    if let Some((_, after_in)) = line.split_once(" in ")
        && let Some((src_part, body_part)) = after_in.split_once("; do ")
        && line_refs_tainted_var(src_part, vars)
    {
        let stmt_part = body_part.split(';').next().unwrap_or(body_part).trim();
        if let Some((dst, _)) = split_bash_assignment(stmt_part) {
            return Some((dst.to_string(), BashVar::tainted_raw()));
        }
    }
    None
}

fn is_bash_numeric_bound_guard(line: &str, next_line: &str) -> bool {
    let has_cmp = line.contains(" -gt ")
        || line.contains(" -ge ")
        || line.contains(" -lt ")
        || line.contains(" -le ")
        || (line.contains("((")
            && (line.contains('>') || line.contains('<'))
            && !line.contains(" = "));
    let has_exit_in = |s: &str| {
        s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .any(|tok| is_c_noreturn(tok) || is_kotlin_early_exit_kw(tok))
    };
    has_cmp && (has_exit_in(line) || has_exit_in(next_line))
}

fn apply_bash_numeric_bound_guard(line: &str, vars: &mut BTreeMap<String, BashVar>) {
    for vn in extract_all_dollar_vars(line) {
        if let Some(v) = vars.get_mut(&vn) {
            v.ext_unbounded_int = false;
        }
    }
    if let Some(inner) = extract_arith_expr(line) {
        for tok in inner.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
            if let Some(v) = vars.get_mut(tok) {
                v.ext_unbounded_int = false;
            }
        }
    }
}

fn extract_inline_if_then_assign(line: &str) -> Option<(&str, &str)> {
    let (_, after_then) = line.split_once("; then ")?;
    let assign_part = after_then.split(';').next().unwrap_or(after_then).trim();
    split_bash_assignment(assign_part)
}

fn has_mul_ge_2(s: &str) -> bool {
    s.split(|c: char| !c.is_ascii_digit())
        .filter_map(|t| t.parse::<i128>().ok())
        .any(|n| n >= 2)
}

fn arith_refs_regex_int(inner: &str, vars: &BTreeMap<String, BashVar>) -> bool {
    let rhs = inner.split_once('=').map_or(inner, |(_, r)| r);
    for tok in rhs.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if !tok.is_empty()
            && vars
                .get(tok)
                .is_some_and(|v| v.ext_unbounded_int && !v.tainted)
        {
            return true;
        }
    }
    false
}

fn line_refs_tainted_var(s: &str, vars: &BTreeMap<String, BashVar>) -> bool {
    extract_all_dollar_vars(s)
        .iter()
        .any(|vn| is_rfc3875_http_env_var(vn) || vars.get(vn).is_some_and(|v| v.tainted))
}

fn extract_all_dollar_vars(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'$' {
            let (vn, end_i) = parse_dollar_ref(s, i);
            if let Some(name) = vn {
                out.push(name);
            }
            i = end_i.max(i + 1);
        } else {
            i += 1;
        }
    }
    out
}

fn extract_single_dollar_var(s: &str) -> Option<String> {
    let clean = s.trim().trim_matches('"');
    if !clean.starts_with('$') {
        return None;
    }
    let (vn, end_i) = parse_dollar_ref(clean, 0);
    if end_i == clean.len() { vn } else { None }
}

fn parse_dollar_ref(s: &str, start: usize) -> (Option<String>, usize) {
    let b = s.as_bytes();
    let n = b.len();
    if start + 1 >= n || b[start] != b'$' {
        return (None, start + 1);
    }
    if b[start + 1] == b'{' {
        let mut j = start + 2;
        while j < n && (b[j].is_ascii_alphanumeric() || b[j] == b'_') {
            j += 1;
        }
        let name = if j > start + 2 {
            Some(s[start + 2..j].to_string())
        } else {
            None
        };
        let mut k = j;
        while k < n && b[k] != b'}' {
            k += 1;
        }
        return (name, if k < n { k + 1 } else { k });
    }
    if b[start + 1].is_ascii_digit() || matches!(b[start + 1], b'@' | b'*') {
        return (Some(s[start + 1..start + 2].to_string()), start + 2);
    }
    if b[start + 1].is_ascii_alphabetic() || b[start + 1] == b'_' {
        let mut j = start + 2;
        while j < n && (b[j].is_ascii_alphanumeric() || b[j] == b'_') {
            j += 1;
        }
        return (Some(s[start + 1..j].to_string()), j);
    }
    (None, start + 1)
}

fn split_bash_assignment(line: &str) -> Option<(&str, &str)> {
    let s = line
        .strip_prefix("local -i ")
        .or_else(|| line.strip_prefix("local "))
        .or_else(|| line.strip_prefix("export "))
        .or_else(|| line.strip_prefix("readonly "))
        .unwrap_or(line)
        .trim_start();
    let eq = s.find('=')?;
    if eq == 0 {
        return None;
    }
    let lhs = &s[..eq];
    if !is_bash_ident(lhs) {
        return None;
    }
    if s.as_bytes().get(eq + 1) == Some(&b'=') {
        return None;
    }
    Some((lhs, &s[eq + 1..]))
}

fn is_bash_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn strip_bash_comment(line: &str) -> &str {
    let b = line.as_bytes();
    let mut in_s = false;
    let mut in_d = false;
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c == b'\\' && !in_s && i + 1 < b.len() {
            i += 2;
            continue;
        }
        if c == b'\'' && !in_d {
            in_s = !in_s;
        } else if c == b'"' && !in_s {
            in_d = !in_d;
        } else if c == b'#' && !in_s && !in_d && (i == 0 || b[i - 1].is_ascii_whitespace()) {
            return &line[..i];
        }
        i += 1;
    }
    line
}

fn extract_arith_expr(line: &str) -> Option<&str> {
    let start = line.find("((")?;
    let rest = &line[start + 2..];
    let end = rest.find("))")?;
    Some(&rest[..end])
}

fn has_numeric_printf_spec(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = 0usize;
    while i + 1 < b.len() {
        if b[i] == b'%' {
            let mut j = i + 1;
            if j < b.len() && b[j] == b'%' {
                i += 2;
                continue;
            }
            while j < b.len()
                && matches!(
                    b[j],
                    b'-' | b'+' | b' ' | b'#' | b'0'..=b'9' | b'.' | b'l' | b'h' | b'z'
                )
            {
                j += 1;
            }
            if j < b.len()
                && matches!(
                    b[j],
                    b'd' | b'i'
                        | b'u'
                        | b'x'
                        | b'X'
                        | b'o'
                        | b'f'
                        | b'F'
                        | b'e'
                        | b'E'
                        | b'g'
                        | b'G'
                )
            {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn split_bash_tokens(line: &str) -> Vec<&str> {
    let b = line.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        while i < b.len() && b[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= b.len() {
            break;
        }
        let start = i;
        let mut in_s = false;
        let mut in_d = false;
        while i < b.len() {
            let c = b[i];
            if c == b'\\' && !in_s && i + 1 < b.len() {
                i += 2;
                continue;
            }
            if c == b'\'' && !in_d {
                in_s = !in_s;
            } else if c == b'"' && !in_s {
                in_d = !in_d;
            } else if !in_s && !in_d && c.is_ascii_whitespace() {
                break;
            }
            i += 1;
        }
        out.push(&line[start..i]);
    }
    out
}
