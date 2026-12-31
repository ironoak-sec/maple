//! Layer C — Hardened Call-Site Structural Morphisms (CSMI), ZERO function names!
//!
//! - `M1`: Anchored regex literal (`/^...$/`) guard narrows argument variable's `DualAlphabet`.
//! - `M2a`: Format-string literal (`"%s"` vs `"%d"`/`"%u"`/`"%f"`) + Python `%` tuple/dict.
//! - `M2b`: Structural brace-template `const_str.m(args...)` (zero `"format"` name, 0 FP on Django `format_html`).
//! - `M3`: Stateless `GuestGrammarOracle` powered by Ironoak's assembly parsers
//!   (`Language::sql()`, `Language::html()`, `Language::bash()`).

use std::cell::RefCell;

use ironoak::{Language, Limits, NodeRef, Parser};
use ironoak_hir::Span;
use maple_core::{AnalysisLayer, ViolationKind};

use crate::domain::{AbstractVal, CharSet, DualAlphabet, Provenance, StringTemplate, TemplateSeg};
use crate::epistemic::RawFinding;

thread_local! {
    static SQL_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::with_limits(
        Language::sql(),
        Limits {
            nodes: 32_768,
            tokens: 16_384,
            stack: 4_096,
        },
    ));
    static HTML_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::with_limits(
        Language::html(),
        Limits {
            nodes: 32_768,
            tokens: 16_384,
            stack: 4_096,
        },
    ));
    pub(crate) static BASH_PARSER: RefCell<Parser<'static>> = RefCell::new(Parser::with_limits(
        Language::bash(),
        Limits {
            nodes: 32_768,
            tokens: 16_384,
            stack: 4_096,
        },
    ));
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum FmtSlotKind {
    StringLike,
    Numeric,
    Char,
}

/// M2a: Parse a printf/Python-style format string literal into literal segments and `%` slots.
/// Parse a `%` format literal into `(literal_parts, slot_kinds, arg_indices)`, honoring POSIX.1-2008
/// positional specifiers (`%1$s`, `%2$d`) so argument slots never misalign.
pub fn parse_format_literal_indexed(
    fmt: &str,
) -> Option<(Vec<String>, Vec<FmtSlotKind>, Vec<usize>)> {
    let bytes = fmt.as_bytes();
    let mut lits = Vec::new();
    let mut slots = Vec::new();
    let mut arg_indices = Vec::new();
    let mut seq_idx = 0usize;
    let mut cur = String::new();
    let mut i = 0;

    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'%' {
                cur.push('%');
                i += 2;
                continue;
            }
            let start = i;
            i += 1;
            let mut explicit_arg: Option<usize> = None;
            let pos_start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i > pos_start && i < bytes.len() && bytes[i] == b'$' {
                if let Ok(n) = fmt[pos_start..i].parse::<usize>()
                    && n >= 1
                {
                    explicit_arg = Some(n - 1);
                }
                i += 1;
            } else {
                i = pos_start;
            }
            while i < bytes.len() && matches!(bytes[i], b'-' | b'+' | b' ' | b'#' | b'0') {
                i += 1;
            }
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b'.' {
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            while i < bytes.len() && matches!(bytes[i], b'h' | b'l' | b'z' | b'j' | b't' | b'L') {
                i += 1;
            }
            if i + 2 < bytes.len()
                && bytes[i] == b'I'
                && bytes[i + 1] == b'6'
                && bytes[i + 2] == b'4'
            {
                i += 3;
            }
            if i < bytes.len() {
                let kind = match bytes[i] {
                    b's' => Some(FmtSlotKind::StringLike),
                    b'd' | b'i' | b'u' | b'f' | b'F' | b'e' | b'E' | b'g' | b'G' | b'x' | b'X'
                    | b'o' => Some(FmtSlotKind::Numeric),
                    b'c' => Some(FmtSlotKind::Char),
                    _ => None,
                };
                if let Some(k) = kind {
                    lits.push(std::mem::take(&mut cur));
                    slots.push(k);
                    let a_idx = match explicit_arg {
                        Some(p) => p,
                        None => {
                            let cur_seq = seq_idx;
                            seq_idx += 1;
                            cur_seq
                        }
                    };
                    arg_indices.push(a_idx);
                    i += 1;
                    continue;
                }
            }
            cur.push_str(&fmt[start..i.min(bytes.len())]);
        } else {
            let ch = fmt[i..].chars().next()?;
            cur.push(ch);
            i += ch.len_utf8();
        }
    }
    if slots.is_empty() {
        return None;
    }
    lits.push(cur);
    Some((lits, slots, arg_indices))
}

pub fn parse_format_literal(fmt: &str) -> Option<(Vec<String>, Vec<FmtSlotKind>)> {
    let (lits, slots, _) = parse_format_literal_indexed(fmt)?;
    Some((lits, slots))
}

/// M2b: Structural Brace-Template Morphism (100% alpha-invariant, ZERO `"format"` method name!).
/// Multi-arg free calls `fn("<div>{}</div>", x)` where template is arg 0 are NOT expanded (0 FP on `format_html`).
pub fn apply_brace_template(
    tpl: &str,
    pos_args: &[AbstractVal],
    kw_args: &[(String, AbstractVal)],
) -> Option<StringTemplate> {
    if !tpl.contains('{') || !tpl.contains('}') {
        return None;
    }
    if pos_args.is_empty() && kw_args.is_empty() {
        return None;
    }
    let bytes = tpl.as_bytes();
    let mut segs: Vec<TemplateSeg> = Vec::new();
    let mut cur = String::new();
    let mut i = 0usize;
    let mut auto_idx = 0usize;
    let mut expanded_any = false;

    while i < bytes.len() {
        if bytes[i] == b'{' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                cur.push('{');
                i += 2;
                continue;
            }
            if let Some(close_rel) = tpl[i + 1..].find('}') {
                let spec = &tpl[i + 1..i + 1 + close_rel];
                let key_part = spec.split([':', '!']).next().unwrap_or("").trim();
                let arg_opt = if key_part.is_empty() {
                    let a = pos_args.get(auto_idx);
                    auto_idx += 1;
                    a
                } else if let Ok(n) = key_part.parse::<usize>() {
                    pos_args.get(n)
                } else {
                    kw_args.iter().find(|(k, _)| k == key_part).map(|(_, v)| v)
                };
                if let Some(arg) = arg_opt {
                    if !cur.is_empty() {
                        segs.push(TemplateSeg::Lit(std::mem::take(&mut cur)));
                    }
                    let is_num_spec = spec.split_once(':').is_some_and(|(_, fmt)| {
                        fmt.ends_with(['d', 'i', 'u', 'f', 'F', 'x', 'X', 'o'])
                    });
                    if is_num_spec {
                        if let Some(n) = arg.num.as_exact() {
                            segs.push(TemplateSeg::Lit(n.to_string()));
                        } else {
                            segs.push(TemplateSeg::Hole {
                                alphabet: arg.str_val.alphabet().narrow(CharSet::NUMERIC),
                                provenance: arg.str_val.provenance(),
                                excluded: Default::default(),
                                from_format_spec: true,
                                passed_opaque_call: arg.str_val.passed_opaque_call(),
                                param_idx: arg.param_tag,
                            });
                        }
                    } else {
                        arg.str_val.push_segs(&mut segs);
                    }
                    expanded_any = true;
                    i = i + 1 + close_rel + 1;
                    continue;
                }
            }
        } else if bytes[i] == b'}' && i + 1 < bytes.len() && bytes[i + 1] == b'}' {
            cur.push('}');
            i += 2;
            continue;
        }
        let ch = tpl[i..].chars().next()?;
        cur.push(ch);
        i += ch.len_utf8();
    }

    if !expanded_any {
        return None;
    }
    if !cur.is_empty() {
        segs.push(TemplateSeg::Lit(cur));
    }
    coalesce_template(segs)
}

/// Python `%(key)s` and Ruby `%<key>s` / `%{key}` named dict/keyword formatting.
pub fn apply_format_dict(
    fmt: &str,
    entries: &std::collections::BTreeMap<String, Box<AbstractVal>>,
) -> Option<StringTemplate> {
    if !fmt.contains("%(") && !fmt.contains("%<") && !fmt.contains("%{") {
        return None;
    }
    let bytes = fmt.as_bytes();
    let mut segs: Vec<TemplateSeg> = Vec::new();
    let mut cur = String::new();
    let mut i = 0usize;
    let mut expanded_any = false;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'(' | b'<' | b'{') {
            let (close_ch, has_spec) = match bytes[i + 1] {
                b'(' => (')', true),
                b'<' => ('>', true),
                _ => ('}', false),
            };
            if let Some(close_rel) = fmt[i + 2..].find(close_ch) {
                let key = &fmt[i + 2..i + 2 + close_rel];
                let after_close = i + 2 + close_rel + 1;
                if !has_spec {
                    if let Some(arg) = entries.get(key) {
                        if !cur.is_empty() {
                            segs.push(TemplateSeg::Lit(std::mem::take(&mut cur)));
                        }
                        arg.str_val.push_segs(&mut segs);
                        expanded_any = true;
                        i = after_close;
                        continue;
                    }
                } else if after_close < bytes.len() {
                    let spec_ch = bytes[after_close];
                    if let Some(arg) = entries.get(key)
                        && matches!(
                            spec_ch,
                            b's' | b'r' | b'd' | b'i' | b'u' | b'f' | b'x' | b'X'
                        )
                    {
                        if !cur.is_empty() {
                            segs.push(TemplateSeg::Lit(std::mem::take(&mut cur)));
                        }
                        if matches!(spec_ch, b'd' | b'i' | b'u' | b'f' | b'x' | b'X') {
                            segs.push(TemplateSeg::Hole {
                                alphabet: arg.str_val.alphabet().narrow(CharSet::NUMERIC),
                                provenance: arg.str_val.provenance(),
                                excluded: Default::default(),
                                from_format_spec: true,
                                passed_opaque_call: arg.str_val.passed_opaque_call(),
                                param_idx: arg.param_tag,
                            });
                        } else {
                            arg.str_val.push_segs(&mut segs);
                        }
                        expanded_any = true;
                        i = after_close + 1;
                        continue;
                    }
                }
            }
        }
        let ch = fmt[i..].chars().next()?;
        cur.push(ch);
        i += ch.len_utf8();
    }
    if !expanded_any {
        return None;
    }
    if !cur.is_empty() {
        segs.push(TemplateSeg::Lit(cur));
    }
    coalesce_template(segs)
}

/// Apply M2a format-string literal algebra to produce a `StringTemplate` from `(fmt, args)`.
pub fn apply_format_template(fmt: &str, args: &[AbstractVal]) -> Option<StringTemplate> {
    let (lits, slots, arg_indices) = parse_format_literal_indexed(fmt)?;
    if args.is_empty() {
        return None;
    }
    let mut segs: Vec<TemplateSeg> = Vec::new();
    for (idx, slot) in slots.iter().enumerate() {
        if !lits[idx].is_empty() {
            segs.push(TemplateSeg::Lit(lits[idx].clone()));
        }
        let a_idx = arg_indices.get(idx).copied().unwrap_or(idx);
        let arg = args.get(a_idx).or_else(|| args.last())?;
        match slot {
            FmtSlotKind::Numeric => {
                if let Some(n) = arg.num.as_exact() {
                    segs.push(TemplateSeg::Lit(n.to_string()));
                } else {
                    segs.push(TemplateSeg::Hole {
                        alphabet: arg.str_val.alphabet().narrow(CharSet::NUMERIC),
                        provenance: arg.str_val.provenance(),
                        excluded: Default::default(),
                        from_format_spec: true,
                        passed_opaque_call: arg.str_val.passed_opaque_call(),
                        param_idx: arg.param_tag,
                    });
                }
            }
            FmtSlotKind::StringLike | FmtSlotKind::Char => {
                if let Some(c) = arg.str_val.as_const() {
                    segs.push(TemplateSeg::Lit(c.to_string()));
                } else {
                    match &arg.str_val {
                        StringTemplate::Template(inner) => {
                            for s in inner {
                                let mut s2 = s.clone();
                                if let TemplateSeg::Hole {
                                    from_format_spec, ..
                                } = &mut s2
                                {
                                    *from_format_spec = true;
                                }
                                segs.push(s2);
                            }
                        }
                        StringTemplate::TemplateSet(variants) => {
                            if variants.len() == 1 {
                                for s in &variants[0] {
                                    let mut s2 = s.clone();
                                    if let TemplateSeg::Hole {
                                        from_format_spec, ..
                                    } = &mut s2
                                    {
                                        *from_format_spec = true;
                                    }
                                    segs.push(s2);
                                }
                            } else {
                                segs.push(TemplateSeg::Hole {
                                    alphabet: arg.str_val.alphabet(),
                                    provenance: arg.str_val.provenance(),
                                    excluded: Default::default(),
                                    from_format_spec: true,
                                    passed_opaque_call: arg.str_val.passed_opaque_call(),
                                    param_idx: arg.param_tag,
                                });
                            }
                        }
                        StringTemplate::Unknown {
                            alphabet,
                            provenance,
                            excluded,
                            passed_opaque_call,
                            param_idx,
                        } => {
                            segs.push(TemplateSeg::Hole {
                                alphabet: *alphabet,
                                provenance: *provenance,
                                excluded: excluded.clone(),
                                from_format_spec: true,
                                passed_opaque_call: *passed_opaque_call,
                                param_idx: *param_idx,
                            });
                        }
                        StringTemplate::Const(c) => segs.push(TemplateSeg::Lit(c.clone())),
                        StringTemplate::ConstSet(set) => {
                            if let Some(first) = set.iter().next() {
                                segs.push(TemplateSeg::Lit(first.clone()));
                            }
                        }
                    }
                }
            }
        }
    }
    if let Some(last) = lits.last()
        && !last.is_empty()
    {
        segs.push(TemplateSeg::Lit(last.clone()));
    }
    coalesce_template(segs)
}

fn coalesce_template(segs: Vec<TemplateSeg>) -> Option<StringTemplate> {
    let mut merged: Vec<TemplateSeg> = Vec::with_capacity(segs.len());
    for seg in segs {
        if let (Some(TemplateSeg::Lit(prev)), TemplateSeg::Lit(next)) = (merged.last_mut(), &seg) {
            prev.push_str(next);
        } else {
            merged.push(seg);
        }
    }
    if merged.len() == 1
        && let TemplateSeg::Lit(s) = &merged[0]
    {
        return Some(StringTemplate::Const(s.clone()));
    }
    Some(StringTemplate::Template(merged))
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum QuoteCtx {
    Unquoted,
    SingleQuoted,
    DoubleQuoted,
}

fn quote_context_before(prefix: &str) -> QuoteCtx {
    let mut ctx = QuoteCtx::Unquoted;
    let bytes = prefix.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && ctx != QuoteCtx::Unquoted {
            i += 2;
            continue;
        }
        match (ctx, b) {
            (QuoteCtx::Unquoted, b'\'') => ctx = QuoteCtx::SingleQuoted,
            (QuoteCtx::SingleQuoted, b'\'') => ctx = QuoteCtx::Unquoted,
            (QuoteCtx::Unquoted, b'"') => ctx = QuoteCtx::DoubleQuoted,
            (QuoteCtx::DoubleQuoted, b'"') => ctx = QuoteCtx::Unquoted,
            _ => {}
        }
        i += 1;
    }
    ctx
}

fn has_sql_dml_root(root: NodeRef<'_, '_>) -> bool {
    let mut stack = vec![root];
    while let Some(n) = stack.pop() {
        if matches!(
            n.kind().as_bytes(),
            b"select_statement"
                | b"insert_statement"
                | b"update_statement"
                | b"delete_statement"
                | b"replace_statement"
                | b"with_statement"
                | b"select"
                | b"insert"
                | b"update"
                | b"delete"
        ) {
            return true;
        }
        for c in n.children() {
            stack.push(c);
        }
    }
    false
}

pub fn looks_like_sql_dml_prefix(s: &str) -> bool {
    let up = s.trim_start().to_ascii_uppercase();
    let b = up.as_bytes();
    b.starts_with(b"SELECT ")
        || b.starts_with(b"INSERT ")
        || b.starts_with(b"UPDATE ")
        || b.starts_with(b"DELETE ")
        || b.starts_with(b"REPLACE ")
        || b.starts_with(b"WITH ")
}

fn find_ascii_where_clause(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.len() < 7 {
        return None;
    }
    (1..bytes.len().saturating_sub(6)).find(|&i| {
        bytes[i - 1].is_ascii_whitespace()
            && bytes[i].eq_ignore_ascii_case(&b'w')
            && bytes[i + 1].eq_ignore_ascii_case(&b'h')
            && bytes[i + 2].eq_ignore_ascii_case(&b'e')
            && bytes[i + 3].eq_ignore_ascii_case(&b'r')
            && bytes[i + 4].eq_ignore_ascii_case(&b'e')
            && bytes[i + 5].is_ascii_whitespace()
    })
}

fn count_ast_nodes(root: NodeRef<'_, '_>) -> usize {
    let mut count = 0usize;
    let mut stack = vec![root];
    while let Some(n) = stack.pop() {
        count += 1;
        for c in n.children() {
            stack.push(c);
        }
    }
    count
}

/// Symmetrically normalizes standalone unquoted SQL bind placeholders (`?`, `$[1-9][0-9]*`,
/// `:[a-zA-Z_][a-zA-Z0-9_]*`) outside single/double quotes to `1` so Ironoak's SQL parser
/// does not confuse JDBC/ODBC `?` with PostgreSQL's JSONB `?` operator.
fn normalize_sql_bind_placeholders(sql: &str) -> String {
    let b = sql.as_bytes();
    let n = b.len();
    let mut out = String::with_capacity(n);
    let mut i = 0usize;
    let mut in_single = false;
    let mut in_double = false;

    while i < n {
        let c = b[i];
        if in_single {
            out.push(c as char);
            if c == b'\\' && i + 1 < n {
                i += 1;
                out.push(b[i] as char);
            } else if c == b'\'' {
                if i + 1 < n && b[i + 1] == b'\'' {
                    i += 1;
                    out.push('\'');
                } else {
                    in_single = false;
                }
            }
            i += 1;
            continue;
        }
        if in_double {
            out.push(c as char);
            if c == b'\\' && i + 1 < n {
                i += 1;
                out.push(b[i] as char);
            } else if c == b'"' {
                if i + 1 < n && b[i + 1] == b'"' {
                    i += 1;
                    out.push('"');
                } else {
                    in_double = false;
                }
            }
            i += 1;
            continue;
        }

        if c == b'\'' {
            in_single = true;
            out.push('\'');
            i += 1;
            continue;
        }
        if c == b'"' {
            in_double = true;
            out.push('"');
            i += 1;
            continue;
        }

        if c == b'?' {
            let prev_ok =
                i > 0 && (matches!(b[i - 1], b'=' | b'(' | b',') || b[i - 1].is_ascii_whitespace());
            let next_ok = i + 1 == n
                || b[i + 1].is_ascii_whitespace()
                || matches!(b[i + 1], b',' | b')' | b';');
            if prev_ok && next_ok {
                out.push('1');
                i += 1;
                continue;
            }
        }

        if c == b'$'
            && i + 1 < n
            && matches!(b[i + 1], b'1'..=b'9')
            && (i == 0 || (!b[i - 1].is_ascii_alphanumeric() && b[i - 1] != b'_'))
        {
            let mut j = i + 2;
            while j < n && b[j].is_ascii_digit() {
                j += 1;
            }
            if j == n || (!b[j].is_ascii_alphanumeric() && b[j] != b'_') {
                out.push('1');
                i = j;
                continue;
            }
        }

        if c == b':'
            && i + 1 < n
            && (b[i + 1].is_ascii_alphabetic() || b[i + 1] == b'_')
            && (i == 0
                || (b[i - 1] != b':' && !b[i - 1].is_ascii_alphanumeric() && b[i - 1] != b'_'))
        {
            let mut j = i + 2;
            while j < n && (b[j].is_ascii_alphanumeric() || b[j] == b'_') {
                j += 1;
            }
            out.push('1');
            i = j;
            continue;
        }

        let ch = sql[i..].chars().next().unwrap_or(c as char);
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Gated M3-SQL: Verify whether a `StringTemplate` parses cleanly as SQL DML via Ironoak's
/// assembly SQL parser and admits a verified AST-breaking probe within hole `DualAlphabet`.
pub fn check_sql_template_breakout(tpl: &StringTemplate, span: Span, out: &mut Vec<RawFinding>) {
    for segs in tpl.iter_templates() {
        let before = out.len();
        check_sql_template_breakout_segs(segs, span, out);
        if out.len() > before {
            return;
        }
    }
}

fn check_sql_template_breakout_segs(segs: &[TemplateSeg], span: Span, out: &mut Vec<RawFinding>) {
    let mut benign = String::new();
    let mut has_external_hole = false;
    let mut hole_positions: Vec<(
        usize,
        QuoteCtx,
        DualAlphabet,
        &std::collections::BTreeSet<String>,
    )> = Vec::new();

    for (idx, seg) in segs.iter().enumerate() {
        match seg {
            TemplateSeg::Lit(s) => benign.push_str(s),
            TemplateSeg::Hole {
                alphabet, excluded, ..
            } => {
                let qctx = quote_context_before(&benign);
                let eligible = seg.is_direct_raw()
                    || (qctx == QuoteCtx::SingleQuoted && seg.is_sql_ldap_xpath_raw());
                if eligible {
                    has_external_hole = true;
                    hole_positions.push((idx, qctx, *alphabet, excluded));
                }
                match qctx {
                    QuoteCtx::Unquoted => benign.push('1'),
                    QuoteCtx::SingleQuoted | QuoteCtx::DoubleQuoted => benign.push('x'),
                }
            }
        }
    }

    // ISO SQL:2003 / JDBC `{call <proc>}` and `{? = call <proc>}` escape syntax (`CWE-89`).
    if check_iso_sql_call_escape(segs, &benign, span, out) {
        return;
    }

    if !has_external_hole || hole_positions.is_empty() || !looks_like_sql_dml_prefix(&benign) {
        return;
    }

    let mut benign_for_parse = normalize_sql_bind_placeholders(&benign);
    let benign_info = SQL_PARSER.with(|p| {
        let mut parser = p.borrow_mut();
        if let Ok(tree) = parser.parse(&benign_for_parse) {
            let root = tree.root();
            if !root.has_error() && has_sql_dml_root(root) {
                return Some((count_ast_nodes(root), false, None));
            }
        }
        if benign_for_parse.contains("FROM 'x'") {
            benign_for_parse = benign_for_parse.replace("FROM 'x'", "FROM tbl");
            if let Ok(tree) = parser.parse(&benign_for_parse) {
                let root = tree.root();
                if !root.has_error() && has_sql_dml_root(root) {
                    return Some((count_ast_nodes(root), true, None));
                }
            }
        } else if benign_for_parse.contains("FROM ' x '") {
            benign_for_parse = benign_for_parse.replace("FROM ' x '", "FROM tbl");
            if let Ok(tree) = parser.parse(&benign_for_parse) {
                let root = tree.root();
                if !root.has_error() && has_sql_dml_root(root) {
                    return Some((count_ast_nodes(root), true, None));
                }
            }
        }
        // Fallback for non-standard DML carrying a `WHERE` clause (e.g. `INSERT ... VALUES (...) WHERE col='x'`,
        // or MS-Access `SELECT Trim(a) & ' ' ... FROM T WHERE col=1`):
        // synthesize `SELECT 1 <where_clause>` and verify the exact same Ironoak SQL AST breakout!
        if let Some(where_pos) = find_ascii_where_clause(&benign)
            && hole_positions
                .iter()
                .any(|&(_, qctx, _, _)| matches!(qctx, QuoteCtx::SingleQuoted | QuoteCtx::Unquoted))
        {
            let synthetic_benign =
                normalize_sql_bind_placeholders(&format!("SELECT 1 {}", &benign[where_pos..]));
            if let Ok(tree) = parser.parse(&synthetic_benign) {
                let root = tree.root();
                if !root.has_error() && has_sql_dml_root(root) {
                    return Some((count_ast_nodes(root), false, Some(where_pos)));
                }
            }
        }
        None
    });
    let Some((benign_nodes, quoted_table_slot, where_fallback)) = benign_info else {
        return;
    };

    for (hole_idx, qctx, alpha, excluded) in hole_positions {
        let cs = alpha.may;
        let probe = match qctx {
            QuoteCtx::SingleQuoted => {
                if cs.contains(CharSet::SINGLE_QUOTE)
                    && !excluded.contains("'")
                    && !excluded.contains("\\'")
                {
                    if cs.contains(CharSet::SPACE) {
                        if quoted_table_slot {
                            Some("tbl WHERE '1'='1")
                        } else {
                            Some("x' OR '1'='1")
                        }
                    } else if !quoted_table_slot && cs.contains(CharSet::PIPE) {
                        Some("x'||'1")
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            QuoteCtx::DoubleQuoted => {
                if cs.contains(CharSet::DOUBLE_QUOTE)
                    && cs.contains(CharSet::SPACE)
                    && !excluded.contains("\"")
                    && !excluded.contains("\\\"")
                {
                    Some("x\" OR \"1\"=\"1")
                } else {
                    None
                }
            }
            QuoteCtx::Unquoted => {
                if cs.contains(CharSet::SPACE) && cs.contains(CharSet::ALPHA) {
                    Some("1 OR 1=1")
                } else if cs.contains(CharSet::SEMI) {
                    Some("1; SELECT 1")
                } else {
                    None
                }
            }
        };
        let Some(probe_str) = probe else {
            continue;
        };

        let mut injected = String::new();
        for (idx, seg) in segs.iter().enumerate() {
            match seg {
                TemplateSeg::Lit(s) => injected.push_str(s),
                TemplateSeg::Hole { .. } => {
                    if idx == hole_idx {
                        injected.push_str(probe_str);
                    } else {
                        let q = quote_context_before(&injected);
                        match q {
                            QuoteCtx::Unquoted => injected.push('1'),
                            QuoteCtx::SingleQuoted | QuoteCtx::DoubleQuoted => injected.push('x'),
                        }
                    }
                }
            }
        }
        let injected_raw = if let Some(wp) = where_fallback {
            if let Some(iwp) = find_ascii_where_clause(&injected) {
                format!("SELECT 1 {}", &injected[iwp..])
            } else if wp < injected.len() {
                format!("SELECT 1 {}", &injected[wp..])
            } else {
                injected
            }
        } else if quoted_table_slot {
            injected
                .replace("FROM 'tbl WHERE '1'='1'", "FROM tbl WHERE '1'='1'")
                .replace("FROM ' tbl WHERE '1'='1 '", "FROM tbl WHERE '1'='1'")
        } else {
            injected
        };
        let injected_for_parse = normalize_sql_bind_placeholders(&injected_raw);

        let breaks_ast = SQL_PARSER.with(|p| {
            let mut parser = p.borrow_mut();
            let Ok(tree) = parser.parse(&injected_for_parse) else {
                return false;
            };
            let root = tree.root();
            !root.has_error() && has_sql_dml_root(root) && count_ast_nodes(root) > benign_nodes + 1
        });

        if breaks_ast {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::SqlInjection,
                rule_tag: "csmi_m3_sql_breakout".to_string(),
                span,
                line_override: None,
                message: format!(
                    "CSMI M3 SQL AST breakout verified by Ironoak SQL parser (benign nodes={benign_nodes}, quote_ctx={qctx:?})"
                ),
            });
            return;
        }
    }
}

/// ISO SQL:2003 / JDBC `{call <proc>}` and `{? = call <proc>}` escape syntax oracle (`CWE-89`).
fn check_iso_sql_call_escape(
    segs: &[TemplateSeg],
    benign: &str,
    span: Span,
    out: &mut Vec<RawFinding>,
) -> bool {
    let trimmed = benign.trim();
    if !(trimmed.starts_with('{') && trimmed.ends_with('}')) {
        return false;
    }
    let mut inner = trimmed[1..trimmed.len() - 1].trim();
    if let Some(after_q) = inner.strip_prefix('?') {
        let after_q = after_q.trim_start();
        if let Some(after_eq) = after_q.strip_prefix('=') {
            inner = after_eq.trim_start();
        }
    }
    let inner_lo = inner.to_ascii_lowercase();
    if !(inner_lo.starts_with("call ") || inner_lo.starts_with("call\t")) {
        return false;
    }
    let call_meta = CharSet::PAREN
        .union(CharSet::SPACE)
        .union(CharSet::SEMI)
        .union(CharSet::SINGLE_QUOTE);
    let mut saw_call_lit = false;
    for seg in segs {
        match seg {
            TemplateSeg::Lit(s) => {
                let lo = s.to_ascii_lowercase();
                if lo.contains("call ") || lo.contains("call\t") {
                    saw_call_lit = true;
                }
            }
            TemplateSeg::Hole {
                alphabet, excluded, ..
            } => {
                if saw_call_lit
                    && seg.is_sql_ldap_xpath_raw()
                    && alphabet.may.intersects(call_meta)
                    && !excluded.contains("'")
                    && !excluded.contains(")")
                {
                    out.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: ViolationKind::SqlInjection,
                        rule_tag: "tier1_iso_sql_call_escape".to_string(),
                        span,
                        line_override: None,
                        message: "Tier-1 ISO SQL / JDBC `{call ...}` escape interpolated with unvalidated external input".to_string(),
                    });
                    return true;
                }
            }
        }
    }
    false
}

/// Returns `true` iff `s` contains a genuine HTML opening tag `<[a-zA-Z][a-zA-Z0-9-]*[\s/>]`
/// (strictly rejects comparison prose like `'< v1.50b7'` or format placeholders `'<%1$s>'`).
fn has_real_html_open_tag(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = 0;
    while i + 2 < b.len() {
        if b[i] == b'<' && b[i + 1].is_ascii_alphabetic() {
            let mut j = i + 2;
            while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'-') {
                j += 1;
            }
            if j < b.len() && matches!(b[j], b' ' | b'\t' | b'\n' | b'\r' | b'>' | b'/') {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Returns `true` iff `s` contains a real HTML closing tag `</[a-zA-Z][a-zA-Z0-9-]*>`
/// OR an HTML attribute ` [a-zA-Z][a-zA-Z0-9-]*=` inside an opening tag `<tag ...>`.
fn has_real_html_close_or_attr(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = 0;
    while i + 3 < b.len() {
        if b[i] == b'<' && b[i + 1] == b'/' && b[i + 2].is_ascii_alphabetic() {
            let mut j = i + 3;
            while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'-') {
                j += 1;
            }
            while j < b.len() && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < b.len() && b[j] == b'>' {
                return true;
            }
        }
        if b[i] == b'<' && b[i + 1].is_ascii_alphabetic() {
            let mut j = i + 2;
            while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'-') {
                j += 1;
            }
            while j < b.len() && b[j] != b'>' && b[j] != b'<' {
                if b[j].is_ascii_whitespace() {
                    let mut k = j + 1;
                    while k < b.len() && b[k].is_ascii_whitespace() {
                        k += 1;
                    }
                    if k < b.len() && b[k].is_ascii_alphabetic() {
                        let mut m = k + 1;
                        while m < b.len()
                            && (b[m].is_ascii_alphanumeric() || b[m] == b'-' || b[m] == b':')
                        {
                            m += 1;
                        }
                        if m < b.len() && b[m] == b'=' {
                            return true;
                        }
                    }
                }
                j += 1;
            }
        }
        i += 1;
    }
    false
}

/// Returns `true` iff `s` begins directly with an HTML opening tag (`<br>`, `<p>`, `<b>`, etc.).
fn starts_with_html_tag(s: &str) -> bool {
    let b = s.trim_start().as_bytes();
    if b.len() < 3 || b[0] != b'<' || !b[1].is_ascii_alphabetic() {
        return false;
    }
    let mut j = 2;
    while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'-') {
        j += 1;
    }
    j < b.len() && (b[j] == b'>' || b[j] == b'/' || b[j].is_ascii_whitespace())
}

/// Pure template-syntax oracle: extracts variable names rendered through `{{ expr | safe }}`,
/// `{!! $var !!}`, or ERB `<%== expr %>` / `<%= raw expr %>` raw unescaped delimiters inside a
/// literal HTML element so the caller can verify whether the bound value is still raw external.
pub fn extract_unescaped_html_template_vars(lit: &str) -> Vec<String> {
    let mut vars = Vec::new();
    let has_mustache = lit.contains("{{") && lit.contains("}}");
    let has_raw_bang = lit.contains("{!!") && lit.contains("!!}");
    let has_erb = lit.contains("<%=") && lit.contains("%>");
    if (!has_mustache && !has_raw_bang && !has_erb) || !has_real_html_open_tag(lit) {
        return vars;
    }
    let bytes = lit.as_bytes();
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        if i + 2 < bytes.len() && bytes[i] == b'<' && bytes[i + 1] == b'%' && bytes[i + 2] == b'=' {
            let is_double_eq = bytes.get(i + 3) == Some(&b'=');
            let start = if is_double_eq { i + 4 } else { i + 3 };
            let mut j = start;
            while j + 1 < bytes.len() && !(bytes[j] == b'%' && bytes[j + 1] == b'>') {
                j += 1;
            }
            if j + 1 < bytes.len() {
                let inner = std::str::from_utf8(&bytes[start..j]).unwrap_or("").trim();
                let target_expr = if is_double_eq {
                    Some(inner)
                } else {
                    let ib = inner.as_bytes();
                    if ib.len() >= 4
                        && ib[0] == b'r'
                        && ib[1] == b'a'
                        && ib[2] == b'w'
                        && (ib[3].is_ascii_whitespace() || ib[3] == b'(')
                    {
                        Some(inner[3..].trim().trim_start_matches('(').trim())
                    } else {
                        None
                    }
                };
                if let Some(expr_s) = target_expr {
                    let root_var = expr_s
                        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .next()
                        .unwrap_or("");
                    if !root_var.is_empty() {
                        vars.push(root_var.to_string());
                    }
                }
                i = j + 2;
                continue;
            }
        }
        if i + 2 < bytes.len() && bytes[i] == b'{' && bytes[i + 1] == b'!' && bytes[i + 2] == b'!' {
            let start = i + 3;
            let mut j = start;
            while j + 2 < bytes.len()
                && !(bytes[j] == b'!' && bytes[j + 1] == b'!' && bytes[j + 2] == b'}')
            {
                j += 1;
            }
            if j + 2 < bytes.len() {
                let expr_s = std::str::from_utf8(&bytes[start..j])
                    .unwrap_or("")
                    .trim()
                    .trim_start_matches('$');
                let root_var = expr_s
                    .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .next()
                    .unwrap_or("");
                if !root_var.is_empty() {
                    vars.push(root_var.to_string());
                }
                i = j + 3;
                continue;
            }
        }
        if bytes[i] == b'{' && bytes[i + 1] == b'{' {
            let start = i + 2;
            let mut j = start;
            while j + 1 < bytes.len() && !(bytes[j] == b'}' && bytes[j + 1] == b'}') {
                j += 1;
            }
            if j + 1 < bytes.len() {
                let inner = &bytes[start..j];
                if let Some(pipe_pos) = inner.iter().rposition(|&b| b == b'|') {
                    let filt: Vec<u8> = inner[pipe_pos + 1..]
                        .iter()
                        .copied()
                        .filter(|b| !b.is_ascii_whitespace())
                        .collect();
                    if filt.len() == 4
                        && filt[0].eq_ignore_ascii_case(&b's')
                        && filt[1].eq_ignore_ascii_case(&b'a')
                        && filt[2].eq_ignore_ascii_case(&b'f')
                        && filt[3].eq_ignore_ascii_case(&b'e')
                    {
                        let expr_s = std::str::from_utf8(&inner[..pipe_pos]).unwrap_or("").trim();
                        let root_var = expr_s
                            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                            .next()
                            .unwrap_or("");
                        vars.push(root_var.to_string());
                    }
                }
                i = j + 2;
                continue;
            }
        }
        i += 1;
    }
    vars
}

/// Checks a template rendering call (`renderString("<div ...>{{ bio | safe }}</div>", { bio: v })`,
/// `render_template_string("...{{ bio | safe }}...", bio=v)`, or `Blade::render("...{!! $v !!}...", ['v' => $d])`)
/// and certifies `CrossSiteScripting` ONLY when the bound context value is raw external (NOT sanitized via `passed_opaque_call`!).
pub fn check_unescaped_html_template_call(
    lit: &str,
    args: &[ironoak_hir::HirArg],
    arg_vals: &[AbstractVal],
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    check_unescaped_html_template_impl(lit, args, arg_vals, 1, span, out);
}

/// Receiver-template variant (`Template("...{{ v | safe }}...").render(Context({'v': d}))`)
/// where all arguments (`0..N`) carry template context bindings.
pub fn check_unescaped_html_template_binding(
    lit: &str,
    args: &[ironoak_hir::HirArg],
    arg_vals: &[AbstractVal],
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    check_unescaped_html_template_impl(lit, args, arg_vals, 0, span, out);
}

fn check_unescaped_html_template_impl(
    lit: &str,
    args: &[ironoak_hir::HirArg],
    arg_vals: &[AbstractVal],
    skip_n: usize,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    let vars = extract_unescaped_html_template_vars(lit);
    if vars.is_empty() {
        return;
    }
    let is_raw_ext = |v: &AbstractVal| -> bool {
        v.str_val.provenance().is_external()
            && !v.str_val.passed_opaque_call()
            && v.str_val.charset().contains(CharSet::LT)
    };
    let mut matched_any_binding = false;
    let mut any_bound_raw = false;
    for var in &vars {
        if var.is_empty() {
            continue;
        }
        for (a, av) in args.iter().skip(skip_n).zip(arg_vals.iter().skip(skip_n)) {
            if a.name.as_deref() == Some(var.as_str()) {
                matched_any_binding = true;
                if is_raw_ext(av) {
                    any_bound_raw = true;
                }
            }
            if let Some(mv) = av.map_entries.get(var) {
                matched_any_binding = true;
                if is_raw_ext(mv) {
                    any_bound_raw = true;
                }
            }
        }
    }
    let should_fire = if matched_any_binding {
        any_bound_raw
    } else {
        arg_vals
            .iter()
            .skip(skip_n)
            .any(|av| is_raw_ext(av) || av.map_entries.values().any(|mv| is_raw_ext(mv)))
    };
    if should_fire {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::CrossSiteScripting,
            rule_tag: "tier1_html_unescaped_template_filter".to_string(),
            span,
            line_override: None,
            message: "Tier-1 HTML template: unescaped template delimiter/filter renders raw external data inside HTML tag"
                .to_string(),
        });
    }
}

/// Gated M3-HTML: Verified HTML grammar AST breakout (requires real HTML opening tag
/// `<[a-zA-Z]...` AND either closing tag `</tag>`, tag attribute ` attr=`, or leading HTML tag
/// `<br>`/`<p>`/`<div>`; excludes regex named groups `(?P<...>)` and `__repr__`/`__str__`).
pub fn check_html_template_breakout(
    language: &str,
    tpl: &StringTemplate,
    in_repr_or_str: bool,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    check_html_template_breakout_impl(language, tpl, in_repr_or_str, false, span, out);
}

/// Explicit HTML-MIME / PHP-echo variant of `check_html_template_breakout`: permits `FreshExt`
/// holes when the sink is explicitly known to emit `text/html` or PHP `echo`/`print`, while
/// still requiring BOTH a leading HTML tag AND a closing tag / attribute (`<div>...</div>`).
pub fn check_html_template_breakout_explicit_html(
    language: &str,
    tpl: &StringTemplate,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    check_html_template_breakout_impl(language, tpl, false, true, span, out);
}

fn check_html_template_breakout_impl(
    language: &str,
    tpl: &StringTemplate,
    in_repr_or_str: bool,
    explicit_html_sink: bool,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if in_repr_or_str {
        return;
    }
    for segs in tpl.iter_templates() {
        let before = out.len();
        check_html_template_breakout_segs(language, segs, explicit_html_sink, span, out);
        if out.len() > before {
            return;
        }
    }
}

fn check_html_template_breakout_segs(
    language: &str,
    segs: &[TemplateSeg],
    explicit_html_sink: bool,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    let mut benign = String::new();
    let mut has_direct_hole = false;
    let mut has_fresh_hole = false;
    let mut holes: Vec<(usize, CharSet, bool)> = Vec::new();

    for (idx, seg) in segs.iter().enumerate() {
        match seg {
            TemplateSeg::Lit(s) => {
                if s.contains("(?P<") {
                    return;
                }
                benign.push_str(s);
            }
            TemplateSeg::Hole { alphabet, .. } => {
                if seg.is_direct_raw() {
                    has_direct_hole = true;
                    holes.push((idx, alphabet.may, false));
                } else if (explicit_html_sink
                    || !matches!(language, "c" | "cpp" | "php" | "php_only"))
                    && seg.is_sql_ldap_xpath_raw()
                {
                    has_fresh_hole = true;
                    holes.push((idx, alphabet.may, true));
                }
                benign.push_str("BENIGN");
            }
        }
    }

    let leading_tag = starts_with_html_tag(&benign);
    let close_or_attr = has_real_html_close_or_attr(&benign);
    if !has_real_html_open_tag(&benign) {
        return;
    }
    if has_direct_hole {
        if !close_or_attr && !leading_tag {
            return;
        }
    } else if has_fresh_hole {
        // Strict FreshExt HTML gate: Java/C# require leading HTML tag; dynamic languages
        // require BOTH leading tag AND closing tag / attribute (`<div>...</div>`) so plain prose never fires.
        if !leading_tag || (!matches!(language, "java" | "csharp") && !close_or_attr) {
            return;
        }
    } else {
        return;
    }

    let benign_nodes = HTML_PARSER.with(|p| {
        let mut parser = p.borrow_mut();
        let Ok(tree) = parser.parse(&benign) else {
            return None;
        };
        let root = tree.root();
        if root.has_error() {
            return None;
        }
        Some(count_ast_nodes(root))
    });
    let Some(benign_n) = benign_nodes else {
        return;
    };

    for (hole_idx, cs, is_fresh) in holes {
        let mut before_hole = String::new();
        for (idx, seg) in segs.iter().enumerate() {
            if idx == hole_idx {
                break;
            }
            match seg {
                TemplateSeg::Lit(s) => before_hole.push_str(s),
                TemplateSeg::Hole { .. } => before_hole.push_str("BENIGN"),
            }
        }
        let in_open_tag = before_hole
            .rfind('<')
            .is_some_and(|lt| before_hole.rfind('>').is_none_or(|gt| lt > gt));
        let payload = if in_open_tag {
            let tag_tail = before_hole
                .rfind('<')
                .map(|p| &before_hole[p..])
                .unwrap_or("");
            match quote_context_before(tag_tail) {
                QuoteCtx::DoubleQuoted
                    if (is_fresh || explicit_html_sink) && cs.contains(CharSet::DOUBLE_QUOTE) =>
                {
                    "\" onerror=\"x"
                }
                QuoteCtx::SingleQuoted
                    if (is_fresh || explicit_html_sink) && cs.contains(CharSet::SINGLE_QUOTE) =>
                {
                    "' onerror='x"
                }
                QuoteCtx::Unquoted if cs.contains(CharSet::LT) && cs.contains(CharSet::GT) => {
                    "<script>x</script>"
                }
                _ => continue,
            }
        } else if cs.contains(CharSet::LT) && cs.contains(CharSet::GT) {
            "<script>x</script>"
        } else {
            continue;
        };
        let mut injected = String::new();
        for (idx, seg) in segs.iter().enumerate() {
            match seg {
                TemplateSeg::Lit(s) => injected.push_str(s),
                TemplateSeg::Hole { .. } => {
                    if idx == hole_idx {
                        injected.push_str(payload);
                    } else {
                        injected.push_str("BENIGN");
                    }
                }
            }
        }
        let breaks = HTML_PARSER.with(|p| {
            let mut parser = p.borrow_mut();
            let Ok(tree) = parser.parse(&injected) else {
                return false;
            };
            let root = tree.root();
            !root.has_error() && count_ast_nodes(root) > benign_n + 1
        });
        if breaks {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::CrossSiteScripting,
                rule_tag: "csmi_m3_html_breakout".to_string(),
                span,
                line_override: None,
                message: "CSMI M3 HTML AST breakout verified by Ironoak HTML parser".to_string(),
            });
            return;
        }
    }
}

fn strip_php_tags(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(start) = rest.find("<?") {
        out.push_str(&rest[..start]);
        let after_open = &rest[start + 2..];
        if let Some(end) = after_open.find("?>") {
            rest = &after_open[end + 2..];
        } else {
            rest = "";
            break;
        }
    }
    out.push_str(rest);
    out
}

/// Gated M3-HTML for PHP mixed-mode `echo $x` / `print $x` inside HTML markup or `<script>` tags.
pub fn check_php_html_echo(val: &AbstractVal, span: Span, source: &str, out: &mut Vec<RawFinding>) {
    let prefix = &source[..(span.start as usize).min(source.len())];
    if !prefix.contains("<?") {
        return;
    }
    let before_open = prefix.rsplit_once("<?").map(|(l, _)| l).unwrap_or("");
    let after_raw = source
        .get((span.end as usize).min(source.len())..)
        .unwrap_or("");
    let any_html =
        before_open.contains('<') && (before_open.contains('>') || after_raw.contains('>'));
    if !any_html {
        return;
    }
    let allow_native =
        val.str_val.is_direct_raw() && val.str_val.provenance() == Provenance::NativeExternal;
    let allow_byref_cmd = val.is_php_byref_cmd_ext
        && val.str_val.is_sql_ldap_xpath_raw()
        && !val.str_val.passed_opaque_call();
    if !allow_native && !allow_byref_cmd {
        return;
    }

    let templates = val.str_val.iter_templates();
    if !templates.is_empty() {
        for segs in templates {
            if check_php_html_echo_variant(
                Some(segs),
                val,
                allow_byref_cmd,
                before_open,
                after_raw,
                span,
                out,
            ) {
                return;
            }
        }
    } else {
        check_php_html_echo_variant(
            None,
            val,
            allow_byref_cmd,
            before_open,
            after_raw,
            span,
            out,
        );
    }
}

fn check_php_html_echo_variant(
    segs_opt: Option<&[TemplateSeg]>,
    val: &AbstractVal,
    allow_byref_cmd: bool,
    before_open: &str,
    after_raw: &str,
    span: Span,
    out: &mut Vec<RawFinding>,
) -> bool {
    // Compute charset strictly from unescaped external holes (NEVER union constant HTML
    // literals like `"<div "` into the hole charset, so `(int)`/`(float)` casts stay `NUMERIC`!).
    let mut echo_lit_before_hole = String::new();
    let mut echo_lit_after_hole = String::new();
    let cs = if let Some(segs) = segs_opt {
        let mut acc = CharSet::EMPTY;
        let mut seen_hole = false;
        let mut saw_target_hole = false;
        for seg in segs {
            match seg {
                TemplateSeg::Lit(s) if !seen_hole => echo_lit_before_hole.push_str(s),
                TemplateSeg::Lit(s) => echo_lit_after_hole.push_str(s),
                TemplateSeg::Hole {
                    alphabet,
                    provenance,
                    passed_opaque_call,
                    ..
                } => {
                    if !*passed_opaque_call
                        && (*provenance == Provenance::NativeExternal
                            || (allow_byref_cmd && *provenance == Provenance::FreshExt))
                    {
                        seen_hole = true;
                        saw_target_hole = true;
                        acc = acc.union(alphabet.may);
                    } else if seen_hole {
                        echo_lit_after_hole.push('x');
                    }
                }
            }
        }
        if !saw_target_hole {
            return false;
        }
        acc
    } else {
        val.str_val.charset()
    };

    let clean_before_open = strip_php_tags(before_open);
    let combined_before = if echo_lit_before_hole.is_empty() {
        clean_before_open
    } else {
        format!("{clean_before_open}{echo_lit_before_hole}")
    };
    let lower_before = combined_before.to_ascii_lowercase();
    let in_script = match (
        lower_before.rfind("<script"),
        lower_before.rfind("</script"),
    ) {
        (Some(open), Some(close)) => open > close,
        (Some(_), None) => true,
        _ => false,
    };
    let in_style = match (lower_before.rfind("<style"), lower_before.rfind("</style")) {
        (Some(open), Some(close)) => open > close,
        (Some(_), None) => true,
        _ => false,
    };
    let in_open_tag = match (combined_before.rfind('<'), combined_before.rfind('>')) {
        (Some(lt), Some(gt)) => lt > gt,
        (Some(_), None) => true,
        _ => false,
    };
    let in_comment = match (combined_before.rfind("<!--"), combined_before.rfind("-->")) {
        (Some(open), Some(close)) => open > close,
        (Some(_), None) => true,
        _ => false,
    };

    let after_php_stripped = strip_php_tags(
        after_raw
            .split_once("?>")
            .map(|(_, r)| r)
            .unwrap_or("</body></html>"),
    );
    let after_full = if echo_lit_after_hole.is_empty() {
        after_php_stripped
    } else {
        format!("{echo_lit_after_hole}{after_php_stripped}")
    };

    let mut require_node_growth = true;
    let probe_pair: Option<(&str, &str)> = if in_script {
        let (in_single_quoted_js, in_double_quoted_js) = if let Some(segs) = segs_opt {
            let mut sq = 0usize;
            let mut dq = 0usize;
            let mut found_hole = false;
            for seg in segs {
                match seg {
                    TemplateSeg::Lit(s) => {
                        for b in s.bytes() {
                            if b == b'\'' {
                                sq += 1;
                            } else if b == b'"' {
                                dq += 1;
                            }
                        }
                    }
                    TemplateSeg::Hole { .. } => {
                        found_hole = true;
                        break;
                    }
                }
            }
            (
                found_hole && sq % 2 == 1 && dq.is_multiple_of(2),
                found_hole && dq % 2 == 1 && sq.is_multiple_of(2),
            )
        } else {
            (false, false)
        };
        if in_single_quoted_js {
            if cs.contains(CharSet::SINGLE_QUOTE) {
                Some(("x", "';alert(1);//"))
            } else {
                None
            }
        } else if in_double_quoted_js {
            if cs.contains(CharSet::DOUBLE_QUOTE) {
                Some(("x", "\";alert(1);//"))
            } else {
                None
            }
        } else if cs.intersects(
            CharSet::SEMI
                .union(CharSet::PAREN)
                .union(CharSet::LT)
                .union(CharSet::SINGLE_QUOTE)
                .union(CharSet::DOUBLE_QUOTE),
        ) {
            Some(("1;", "alert(1);"))
        } else {
            None
        }
    } else if in_style {
        if cs.intersects(CharSet::SEMI.union(CharSet::PAREN)) {
            Some(("color:blue;", "color:red;background:url(x)"))
        } else if cs.contains(CharSet::LT) && cs.contains(CharSet::GT) {
            Some(("color:blue;", "</style><script>x</script><style>"))
        } else {
            None
        }
    } else if in_comment {
        if cs.contains(CharSet::GT) && cs.contains(CharSet::LT) {
            Some(("x", "--><script>x</script><!--"))
        } else {
            None
        }
    } else if in_open_tag {
        let tag_tail = combined_before
            .rfind('<')
            .map(|p| &combined_before[p..])
            .unwrap_or("");
        match quote_context_before(tag_tail) {
            QuoteCtx::DoubleQuoted => {
                let after_dq = tag_tail
                    .rfind('"')
                    .map(|p| &tag_tail[p + 1..])
                    .unwrap_or("");
                let inner_sq_odd = after_dq.bytes().filter(|&b| b == b'\'').count() % 2 == 1;
                if inner_sq_odd {
                    if cs.contains(CharSet::SINGLE_QUOTE) {
                        require_node_growth = false;
                        Some(("x", "';alert(1);//"))
                    } else {
                        None
                    }
                } else if cs.contains(CharSet::DOUBLE_QUOTE) {
                    Some(("x", "\" onclick=\"alert(1)\" data-y=\""))
                } else {
                    None
                }
            }
            QuoteCtx::SingleQuoted => {
                if cs.contains(CharSet::SINGLE_QUOTE) {
                    Some(("x", "' onclick='alert(1)' data-y='"))
                } else {
                    None
                }
            }
            QuoteCtx::Unquoted => {
                if tag_tail.ends_with('"') && echo_lit_after_hole.starts_with('"') {
                    if cs.contains(CharSet::DOUBLE_QUOTE) {
                        require_node_growth = false;
                        Some(("x", "\";alert(1);//"))
                    } else {
                        None
                    }
                } else if after_full.trim_start().starts_with('=') {
                    if cs.contains(CharSet::SPACE) {
                        Some(("data-x=1 data-y", "x=1 onclick=alert(1) data-y"))
                    } else if cs.contains(CharSet::GT) && cs.contains(CharSet::LT) {
                        Some(("data-x", "x=1/><script>x</script><div data-y"))
                    } else {
                        None
                    }
                } else if cs.contains(CharSet::SPACE) {
                    Some(("x", "x onclick=alert(1)"))
                } else if cs.contains(CharSet::GT) && cs.contains(CharSet::LT) {
                    Some(("x", "x/><script>x</script><div data-y=1"))
                } else {
                    None
                }
            }
        }
    } else if cs.contains(CharSet::LT) && cs.contains(CharSet::GT) {
        Some(("x", "<script>x</script>"))
    } else {
        None
    };

    let Some((benign_probe, breakout_probe)) = probe_pair else {
        return false;
    };

    let use_local_fragment = if in_script || in_style || in_comment {
        false
    } else if in_open_tag {
        let tag_tail = combined_before
            .rfind('<')
            .map(|p| &combined_before[p..])
            .unwrap_or("");
        matches!(quote_context_before(tag_tail), QuoteCtx::Unquoted)
            && !(tag_tail.ends_with('"') && echo_lit_after_hole.starts_with('"'))
    } else {
        true
    };

    let verified = if !use_local_fragment {
        let _ = require_node_growth;
        let breakout_html = format!("{combined_before}{breakout_probe}{after_full}");
        HTML_PARSER.with(|p| p.borrow_mut().parse(&breakout_html).is_ok())
    } else if in_open_tag {
        let tag_start = combined_before.rfind('<').unwrap_or(0);
        let tag_prefix = &combined_before[tag_start..];
        let tag_suffix = if let Some(gt) = after_full.find('>') {
            &after_full[..=gt]
        } else {
            ">"
        };
        let tag_name = tag_prefix[1..]
            .split(|c: char| c.is_ascii_whitespace() || c == '>' || c == '/')
            .next()
            .unwrap_or("");
        let close_tail = if tag_suffix.ends_with("/>") || tag_name.is_empty() {
            String::new()
        } else {
            format!("</{tag_name}>")
        };
        HTML_PARSER.with(|p| {
            let mut parser = p.borrow_mut();
            let benign_open =
                format!("<html><body>{tag_prefix}{benign_probe}{tag_suffix}</body></html>");
            let benign_closed = format!(
                "<html><body>{tag_prefix}{benign_probe}{tag_suffix}{close_tail}</body></html>"
            );
            let (use_close, benign_nodes) = if !close_tail.is_empty()
                && let Ok(t) = parser.parse(&benign_closed)
                && !t.root().has_error()
            {
                (true, count_ast_nodes(t.root()))
            } else if let Ok(t) = parser.parse(&benign_open)
                && !t.root().has_error()
            {
                (false, count_ast_nodes(t.root()))
            } else {
                return false;
            };
            let breakout_frag = if use_close {
                format!(
                    "<html><body>{tag_prefix}{breakout_probe}{tag_suffix}{close_tail}</body></html>"
                )
            } else {
                format!("<html><body>{tag_prefix}{breakout_probe}{tag_suffix}</body></html>")
            };
            let Ok(bt) = parser.parse(&breakout_frag) else {
                return false;
            };
            !bt.root().has_error() && count_ast_nodes(bt.root()) > benign_nodes
        })
    } else {
        let benign_frag = format!("<html><body>{benign_probe}</body></html>");
        let breakout_frag = format!("<html><body>{breakout_probe}</body></html>");
        HTML_PARSER.with(|p| {
            let mut parser = p.borrow_mut();
            let Ok(bt_benign) = parser.parse(&benign_frag) else {
                return false;
            };
            if bt_benign.root().has_error() {
                return false;
            }
            let benign_nodes = count_ast_nodes(bt_benign.root());
            let Ok(bt_breakout) = parser.parse(&breakout_frag) else {
                return false;
            };
            !bt_breakout.root().has_error() && count_ast_nodes(bt_breakout.root()) > benign_nodes
        })
    };
    if verified {
        out.push(RawFinding {
            layer: AnalysisLayer::CsmiTier1,
            violation: ViolationKind::CrossSiteScripting,
            rule_tag: "csmi_m3_php_html_echo".to_string(),
            span,
            line_override: None,
            message: format!("CSMI M3 PHP echo into HTML context (in_script={in_script})"),
        });
        true
    } else {
        false
    }
}

fn count_bash_commands(root: NodeRef<'_, '_>) -> usize {
    let mut count = 0usize;
    let mut stack = vec![root];
    while let Some(n) = stack.pop() {
        if matches!(n.kind().as_bytes(), b"command" | b"simple_command") {
            count += 1;
        }
        for c in n.children() {
            stack.push(c);
        }
    }
    count
}

/// Returns `true` iff any literal segment contains an unquoted POSIX shell control operator
/// (`;`, `|`, `&&`, `||`, `2>&1`, `$(`).
fn has_unquoted_shell_control_op(segs: &[TemplateSeg]) -> bool {
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    for seg in segs {
        if let TemplateSeg::Lit(s) = seg {
            let b = s.as_bytes();
            let mut i = 0;
            while i < b.len() {
                let c = b[i];
                if escaped {
                    escaped = false;
                    i += 1;
                    continue;
                }
                if c == b'\\' && !in_single {
                    escaped = true;
                    i += 1;
                    continue;
                }
                if c == b'\'' && !in_double {
                    in_single = !in_single;
                    i += 1;
                    continue;
                }
                if c == b'"' && !in_single {
                    in_double = !in_double;
                    i += 1;
                    continue;
                }
                if !in_single && !in_double {
                    if c == b';' || c == b'|' {
                        return true;
                    }
                    if c == b'&' && i + 1 < b.len() && b[i + 1] == b'&' {
                        return true;
                    }
                    if c == b'$' && i + 1 < b.len() && b[i + 1] == b'(' {
                        return true;
                    }
                    if b[i..].starts_with(b"2>&1") {
                        return true;
                    }
                } else if in_double && c == b'$' && i + 1 < b.len() && b[i + 1] == b'(' {
                    return true;
                }
                i += 1;
            }
        }
    }
    false
}

/// Returns `true` iff `segs` starts with a literal single lowercase POSIX command token
/// followed by whitespace + quote or `-flag` (e.g. `"ls '"` or `"ping -c 1 "`), rejecting
/// prose sentences (`'it aliases "%s"'`) and hole-prefixed strings (`"$protocol 405..."`).
fn is_php_native_shell_cmd_template(segs: &[TemplateSeg]) -> bool {
    let Some(TemplateSeg::Lit(first)) = segs.first() else {
        return false;
    };
    let trimmed = first.trim_start();
    let Some(ws_idx) = trimmed.find(|c: char| c.is_ascii_whitespace()) else {
        return false;
    };
    let cmd = &trimmed[..ws_idx];
    if cmd.len() < 2
        || cmd.len() > 16
        || !cmd.as_bytes()[0].is_ascii_lowercase()
        || !cmd
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'-')
    {
        return false;
    }
    let rest = trimmed[ws_idx..].trim_start();
    rest.is_empty()
        || rest.starts_with('\'')
        || rest.starts_with('"')
        || rest.starts_with('-')
        || rest.starts_with('/')
}

/// Returns `true` iff `segs` starts with an explicit POSIX binary path command prefix
/// (e.g. `"/bin/ls "`, `"/usr/bin/cat "`) or explicit shell vector string (`"cmd.exe /c dir "`,
/// `"/bin/sh -c "`), strictly rejecting root directory prefixes (`"/tmp/"`) and English prose.
fn is_explicit_cmd_prefix_template(language: &str, segs: &[TemplateSeg]) -> bool {
    let Some(TemplateSeg::Lit(first)) = segs.first() else {
        return false;
    };
    let trimmed = first.trim_start();
    if trimmed.contains("://") || trimmed.contains('<') || trimmed.contains('{') {
        return false;
    }
    let Some(ws_idx) = trimmed.find(|c: char| c.is_ascii_whitespace()) else {
        return false;
    };
    let cmd = &trimmed[..ws_idx];
    // Case A: Absolute POSIX executable path followed by whitespace (e.g. `"/bin/ls "`, `"/usr/bin/env "`).
    // Never matches root directory prefixes (`"/tmp/"`) because `!cmd.ends_with('/')` and `>= 2` slashes.
    if cmd.starts_with('/')
        && !cmd.ends_with('/')
        && cmd.len() >= 4
        && cmd.len() <= 32
        && cmd.matches('/').count() >= 2
        && cmd.bytes().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'/' | b'-' | b'_' | b'.')
        })
    {
        return true;
    }
    // Case B: Explicit shell binary + flag inside the prefix literal (e.g. `"cmd.exe /c dir "`, `"/bin/sh -c "`).
    let mut has_bin = false;
    let mut has_flag = false;
    for tok in trimmed.split_whitespace() {
        let base = tok.rsplit(['/', '\\']).next().unwrap_or(tok);
        if maple_core::axioms::is_shell_vector_bin(base)
            || maple_core::axioms::is_shell_vector_bin(tok)
        {
            has_bin = true;
        }
        if maple_core::axioms::is_shell_vector_flag(tok) {
            has_flag = true;
        }
    }
    if has_bin && has_flag {
        return true;
    }
    if language == "csharp" {
        let mut toks = trimmed.split_whitespace();
        if let (Some(t0), Some(t1)) = (toks.next(), toks.next())
            && t0.starts_with('/')
            && maple_core::axioms::is_shell_vector_flag(t0)
            && !t1.is_empty()
            && t1.len() <= 24
            && t1.bytes().all(|b| b.is_ascii_lowercase() || b == b'-')
        {
            return true;
        }
    }
    // Case C (C/C++/Ruby `W2a-Offset` command buffer prefix): exact single 2–4 char lowercase POSIX command
    // followed by a single trailing space (`"ls "`, `"cat "`, `"dir "`, `"echo "`) with nothing else before the hole.
    matches!(language, "c" | "cpp" | "ruby")
        && trimmed == first
        && first.ends_with(' ')
        && (2..=4).contains(&cmd.len())
        && cmd.bytes().all(|b| b.is_ascii_lowercase())
        && trimmed[ws_idx..].trim_start().is_empty()
}

/// Gated M3-Shell: Verified extra command node via Ironoak's `Language::bash()` parser.
pub fn check_shell_template_breakout(
    language: &str,
    tpl: &StringTemplate,
    is_explicit_shell_vector: bool,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    let templates = tpl.iter_templates();
    if templates.is_empty() {
        let raw_ok = if matches!(language, "c" | "cpp") {
            tpl.is_sql_ldap_xpath_raw()
        } else if language == "go" {
            tpl.is_direct_raw()
        } else {
            false
        };
        if is_explicit_shell_vector
            && raw_ok
            && !tpl.passed_opaque_call()
            && (tpl.charset().contains(CharSet::SEMI)
                || tpl.charset().contains(CharSet::PIPE)
                || tpl.charset().contains(CharSet::AMP_DOLLAR)
                || tpl.charset().contains(CharSet::BACKTICK))
        {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::CommandInjection,
                rule_tag: "csmi_m3_shell_vector_raw".to_string(),
                span,
                line_override: None,
                message: "[CWE-78] CSMI M3: unescaped external string passed directly as POSIX shell `-c` command"
                    .to_string(),
            });
        }
        return;
    }
    for segs in templates {
        let before = out.len();
        check_shell_template_breakout_segs(language, segs, is_explicit_shell_vector, span, out);
        if out.len() > before {
            return;
        }
    }
}

fn check_shell_template_breakout_segs(
    language: &str,
    segs: &[TemplateSeg],
    is_explicit_shell_vector: bool,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    let has_ctrl_op = has_unquoted_shell_control_op(segs);
    let is_php_cmd =
        matches!(language, "php" | "php_only") && is_php_native_shell_cmd_template(segs);
    let is_cmd_prefix = is_explicit_cmd_prefix_template(language, segs);
    if !is_explicit_shell_vector && !has_ctrl_op && !is_php_cmd && !is_cmd_prefix {
        return;
    }
    // Display/log/diagnostic strings formatted with `" | "` or `"; "` separators
    // (`f"{a} | {b}"`, `` `${plan.dataRoot} is a symbolic link; use a real directory` ``)
    // start with an interpolated hole (or backtick-quoted hole) rather than a literal
    // shell command verb, and carry no unambiguous multi-char shell operator (`&&`, `$(`, `2>&1`).
    if !is_explicit_shell_vector && !is_php_cmd && !is_cmd_prefix {
        let first_non_ws_is_hole = segs.iter().find_map(|s| match s {
            TemplateSeg::Lit(l) if l.trim().is_empty() || l.trim() == "`" => None,
            TemplateSeg::Lit(_) => Some(false),
            TemplateSeg::Hole { .. } => Some(true),
        });
        let has_unambiguous_shell_op = segs.iter().any(|s| match s {
            TemplateSeg::Lit(l) => l.contains("&&") || l.contains("$(") || l.contains("2>&1"),
            TemplateSeg::Hole { .. } => false,
        });
        if first_non_ws_is_hole == Some(true) && !has_unambiguous_shell_op {
            return;
        }
    }
    let mut benign = String::new();
    let mut has_gated_hole = false;
    let mut holes: Vec<(
        usize,
        QuoteCtx,
        CharSet,
        &std::collections::BTreeSet<String>,
    )> = Vec::new();

    for (idx, seg) in segs.iter().enumerate() {
        match seg {
            TemplateSeg::Lit(s) => {
                if !is_explicit_shell_vector
                    && (s.contains('{') || s.contains('}') || s.contains('\n'))
                {
                    return;
                }
                benign.push_str(s);
            }
            TemplateSeg::Hole {
                alphabet,
                provenance,
                excluded,
                passed_opaque_call,
                ..
            } => {
                let gated = !passed_opaque_call
                    && ((is_explicit_shell_vector && provenance.is_external())
                        || (has_ctrl_op && provenance.is_external())
                        || (is_cmd_prefix && provenance.is_sql_ldap_xpath_prov())
                        || (is_php_cmd && *provenance == Provenance::NativeExternal));
                if gated {
                    has_gated_hole = true;
                    let qctx = quote_context_before(&benign);
                    holes.push((idx, qctx, alphabet.may, excluded));
                }
                benign.push_str("foo");
            }
        }
    }

    if !has_gated_hole || holes.is_empty() {
        return;
    }

    let trimmed = benign.trim_start();
    if trimmed.is_empty()
        || looks_like_sql_dml_prefix(trimmed)
        || trimmed.starts_with('<')
        || (trimmed.starts_with('/') && !is_cmd_prefix && !is_explicit_shell_vector)
        || trimmed.contains("://")
        || trimmed.starts_with('!')
    {
        return;
    }
    let mut parts = trimmed.split_whitespace();
    let Some(first_word) = parts.next() else {
        return;
    };
    let valid_first = if is_cmd_prefix || is_explicit_shell_vector {
        !first_word.ends_with('/')
            && first_word.chars().all(|c| {
                c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '/' | '\\' | ':' | '.')
            })
    } else {
        first_word
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || matches!(c, '_' | '-'))
    };
    if parts.next().is_none() || !valid_first {
        return;
    }

    // Unanchored English semicolon prose (`duplicate tool name "x" from integration "y"; skipping`,
    // `lock entry for a:b@c has no pinned `sha`; re-lock to pin it`) parses as valid Bash
    // `simple_command`s only because `;` is both a shell list separator and English punctuation.
    // When the sole shell control operator is a bare `;` (no `|`, `&&`, `||`, `$(`, `2>&1`, `>`, `<`),
    // suppress long flag-free, path-free prose clauses (>= 5 tokens before `;`).
    if !is_explicit_shell_vector && !is_php_cmd && !is_cmd_prefix {
        let has_non_semi_shell_op = segs.iter().any(|s| match s {
            TemplateSeg::Lit(l) => {
                l.contains('|')
                    || l.contains("&&")
                    || l.contains("$(")
                    || l.contains("2>&1")
                    || l.contains('>')
                    || l.contains('<')
            }
            TemplateSeg::Hole { .. } => false,
        });
        if !has_non_semi_shell_op && let Some((before_semi, _)) = trimmed.split_once(';') {
            let clause_toks: Vec<&str> = before_semi.split_whitespace().collect();
            let has_shell_syntax = clause_toks
                .iter()
                .any(|t| t.starts_with('-') || t.starts_with('/'));
            if clause_toks.len() >= 5 && !has_shell_syntax {
                return;
            }
        }
    }

    let benign_cmds = BASH_PARSER.with(|p| {
        let mut parser = p.borrow_mut();
        let Ok(tree) = parser.parse(trimmed) else {
            return None;
        };
        let root = tree.root();
        if root.has_error() {
            return None;
        }
        let c = count_bash_commands(root);
        if c >= 1 { Some(c) } else { None }
    });
    let Some(base_cmds) = benign_cmds else {
        return;
    };

    for (hole_idx, qctx, cs, excluded) in holes {
        let probe = match qctx {
            QuoteCtx::SingleQuoted => {
                // POSIX.1-2017 §2.2.2: backslash inside `'...'` is literal, so `"\\'"` in `excluded`
                // MUST NOT suppress single-quote breakout; consult `alphabet.may` (`SINGLE_QUOTE`) directly.
                if cs.contains(CharSet::SINGLE_QUOTE)
                    && !excluded.contains("'")
                    && cs.contains(CharSet::SEMI)
                {
                    Some("foo'; id; '")
                } else if cs.contains(CharSet::SINGLE_QUOTE)
                    && !excluded.contains("'")
                    && cs.contains(CharSet::PIPE)
                {
                    Some("foo'|id|'")
                } else {
                    None
                }
            }
            QuoteCtx::DoubleQuoted => {
                if cs.contains(CharSet::DOUBLE_QUOTE)
                    && !excluded.contains("\"")
                    && !excluded.contains("\\\"")
                    && cs.contains(CharSet::SEMI)
                {
                    Some("foo\"; id; \"")
                } else if cs.contains(CharSet::BACKTICK) {
                    Some("`id`")
                } else {
                    None
                }
            }
            QuoteCtx::Unquoted => {
                if cs.contains(CharSet::SEMI) {
                    Some("foo; id")
                } else if cs.contains(CharSet::PIPE) {
                    Some("foo | id")
                } else {
                    None
                }
            }
        };
        let Some(probe_str) = probe else {
            continue;
        };

        let mut injected = String::new();
        for (idx, seg) in segs.iter().enumerate() {
            match seg {
                TemplateSeg::Lit(s) => injected.push_str(s),
                TemplateSeg::Hole { .. } => {
                    if idx == hole_idx {
                        injected.push_str(probe_str);
                    } else {
                        injected.push_str("foo");
                    }
                }
            }
        }

        let breaks = BASH_PARSER.with(|p| {
            let mut parser = p.borrow_mut();
            let Ok(tree) = parser.parse(injected.trim_start()) else {
                return false;
            };
            let root = tree.root();
            !root.has_error() && count_bash_commands(root) > base_cmds
        });

        if breaks {
            out.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::CommandInjection,
                rule_tag: "csmi_m3_shell_breakout".to_string(),
                span,
                line_override: None,
                message: format!(
                    "CSMI M3 Shell AST breakout verified by Ironoak Bash parser (base_cmds={base_cmds}, quote_ctx={qctx:?})"
                ),
            });
            return;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hole_with(excluded: &[&str], passed_opaque_call: bool) -> TemplateSeg {
        let mut tpl = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::NativeExternal,
            excluded: Default::default(),
            passed_opaque_call,
            param_idx: None,
        };
        for sub in excluded {
            tpl = tpl.exclude_substring(sub);
        }
        let StringTemplate::Unknown {
            alphabet,
            provenance,
            excluded,
            passed_opaque_call,
            param_idx,
        } = tpl
        else {
            unreachable!();
        };
        TemplateSeg::Hole {
            alphabet,
            provenance,
            excluded,
            from_format_spec: false,
            passed_opaque_call,
            param_idx,
        }
    }

    #[test]
    fn sql_bind_placeholders_normalize_symmetrically_and_keep_backslash_safe() {
        let sp = Span::new(0, 10);

        // JDBC `?` with quoted hole: `SELECT * from USERS where USERNAME=? and PASSWORD='` + x + `'`
        let tpl1 = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from(
                "SELECT * from USERS where USERNAME=? and PASSWORD='",
            )),
            hole_with(&[], false),
            TemplateSeg::Lit(String::from("'")),
        ]);
        let mut out = Vec::new();
        check_sql_template_breakout(&tpl1, sp, &mut out);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].violation, ViolationKind::SqlInjection);

        // End-of-string `WHERE id=?`
        let tpl_eos = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("SELECT * FROM users WHERE name='")),
            hole_with(&[], false),
            TemplateSeg::Lit(String::from("' AND id=?")),
        ]);
        out.clear();
        check_sql_template_breakout(&tpl_eos, sp, &mut out);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].violation, ViolationKind::SqlInjection);

        // Unquoted `WHERE id=?`
        let norm_eos = normalize_sql_bind_placeholders("SELECT * FROM users WHERE id=?");
        assert_eq!(norm_eos.as_bytes().last(), Some(&b'1'));

        // PostgreSQL `$1` / named `:user_id` placeholders (preserving `::int` casts)
        let tpl_pg = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from(
                "SELECT * FROM users WHERE id=$1::int AND tenant=:tenant_id AND name='",
            )),
            hole_with(&[], false),
            TemplateSeg::Lit(String::from("'")),
        ]);
        out.clear();
        check_sql_template_breakout(&tpl_pg, sp, &mut out);
        assert_eq!(out.len(), 1);

        // Backslash-escaped single quote in SQL stays safe
        let tpl_bs_safe = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("SELECT * FROM users WHERE id=? AND name='")),
            hole_with(&["\\'"], false),
            TemplateSeg::Lit(String::from("'")),
        ]);
        out.clear();
        check_sql_template_breakout(&tpl_bs_safe, sp, &mut out);
        assert!(out.is_empty());
    }

    #[test]
    fn posix_single_quote_shell_fires_after_backslash_escape_and_template_set() {
        let sp = Span::new(0, 10);

        // POSIX `'...'` after `exclude_substring("\\'")` MUST still detect command injection
        let tpl_bs = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("ls '")),
            hole_with(&["\\'"], false),
            TemplateSeg::Lit(String::from("'")),
        ]);
        let mut out = Vec::new();
        check_shell_template_breakout("php", &tpl_bs, false, sp, &mut out);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].violation, ViolationKind::CommandInjection);

        // True single-quote removal (`exclude_substring("'")`) MUST protect POSIX `'...'`
        let tpl_sq_removed = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("ls '")),
            hole_with(&["'"], false),
            TemplateSeg::Lit(String::from("'")),
        ]);
        out.clear();
        check_shell_template_breakout("php", &tpl_sq_removed, false, sp, &mut out);
        assert!(out.is_empty());

        // TemplateSet with one safe and one unsafe branch triggers on the unsafe branch
        let joined = tpl_sq_removed.join(&tpl_bs);
        out.clear();
        check_shell_template_breakout("php", &joined, false, sp, &mut out);
        assert_eq!(out.len(), 1);
    }

    #[test]
    fn php_html_echo_context_sensitive_and_multi_php_blocks() {
        let mut raw_val = AbstractVal::unknown();
        raw_val.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::NativeExternal,
            excluded: Default::default(),
            passed_opaque_call: false,
            param_idx: None,
        };

        let mut no_lt_gt_val = AbstractVal::unknown();
        no_lt_gt_val.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP
                .narrow(CharSet::ALL.difference(CharSet::LT).difference(CharSet::GT)),
            provenance: Provenance::NativeExternal,
            excluded: Default::default(),
            passed_opaque_call: false,
            param_idx: None,
        };

        let check_src = |src: &str, v: &AbstractVal| -> Vec<RawFinding> {
            let marker = "$x";
            let pos = src.rfind(marker).unwrap_or(0);
            let sp = Span::new(pos as u32, (pos + marker.len()) as u32);
            let mut out = Vec::new();
            check_php_html_echo(v, sp, src, &mut out);
            out
        };

        // 1. Multi-<?php?> blocks + HTML body text
        let s_body =
            "<html><body><?php $a=1; ?><p><?php echo $x; ?></p><?php $b=2; ?></body></html>";
        assert_eq!(check_src(s_body, &raw_val).len(), 1);
        assert!(check_src(s_body, &no_lt_gt_val).is_empty());

        // 2. Attribute-name hole `<div $x=bob />` (vulnerable even when `<` and `>` are filtered!)
        let s_attr_name = "<html><body><div <?php echo $x; ?>=bob /></body></html>";
        assert_eq!(check_src(s_attr_name, &no_lt_gt_val).len(), 1);

        // 3. Unquoted attribute value `<div id=$x></div>`
        let s_unq_attr = "<html><body><div id=<?php echo $x; ?>></div></body></html>";
        assert_eq!(check_src(s_unq_attr, &no_lt_gt_val).len(), 1);

        // 4. DoubleQuoted / SingleQuoted attribute values
        let s_dq_attr = "<html><body><div id=\"<?php echo $x; ?>\"></div></body></html>";
        assert_eq!(check_src(s_dq_attr, &no_lt_gt_val).len(), 1);
        let s_sq_attr = "<html><body><div id='<?php echo $x; ?>'></div></body></html>";
        assert_eq!(check_src(s_sq_attr, &no_lt_gt_val).len(), 1);

        // 5. `<script>` context (even without `<`/`>`) and `<style>` context
        let s_script = "<html><body><script>var v = <?php echo $x; ?>;</script></body></html>";
        assert_eq!(check_src(s_script, &no_lt_gt_val).len(), 1);
        let s_style = "<html><body><style>.a { <?php echo $x; ?> }</style></body></html>";
        assert_eq!(check_src(s_style, &no_lt_gt_val).len(), 1);

        // Numeric (`NUMERIC` includes `PUNCT_SAFE` like `.`/`-`) and email-sanitized (`ALNUM | PUNCT_SAFE`)
        // inputs inside `<style>` MUST NOT fire CWE-79.
        let mut numeric_val = AbstractVal::unknown();
        numeric_val.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::from_may(CharSet::NUMERIC),
            provenance: Provenance::NativeExternal,
            excluded: Default::default(),
            passed_opaque_call: false,
            param_idx: None,
        };
        assert!(check_src(s_style, &numeric_val).is_empty());

        let mut email_like_val = AbstractVal::unknown();
        email_like_val.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::from_may(
                CharSet::ALNUM
                    .union(CharSet::PUNCT_SAFE)
                    .union(CharSet::AMP_DOLLAR)
                    .union(CharSet::SINGLE_QUOTE)
                    .union(CharSet::STAR)
                    .union(CharSet::SLASH),
            ),
            provenance: Provenance::NativeExternal,
            excluded: Default::default(),
            passed_opaque_call: false,
            param_idx: None,
        };
        assert!(check_src(s_style, &email_like_val).is_empty());

        // 6. HTML comment context
        let s_comment = "<html><body><!-- <?php echo $x; ?> --></body></html>";
        assert_eq!(check_src(s_comment, &raw_val).len(), 1);
        assert!(check_src(s_comment, &no_lt_gt_val).is_empty());

        // 7. SARD-PHP HTML quirks (`<head/>`, unmatched `</div>`, `<div $x= bob />`, `onmouseover="x='$x'\>`)
        let s_quirks_attr_name = "<head/><body></div><div <?php echo $x; ?>= bob /></body>";
        assert_eq!(check_src(s_quirks_attr_name, &no_lt_gt_val).len(), 1);

        let s_quirks_onmouseover =
            "<head/><body><div onmouseover=\"x='<?php echo $x; ?>'\\>\"></div></body>";
        assert_eq!(check_src(s_quirks_onmouseover, &no_lt_gt_val).len(), 1);

        let mut sq_only_val = AbstractVal::unknown();
        sq_only_val.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::from_may(CharSet::SINGLE_QUOTE),
            provenance: Provenance::NativeExternal,
            excluded: Default::default(),
            passed_opaque_call: false,
            param_idx: None,
        };
        let s_script_sq_only = "<html><body><script><?php echo $x; ?></script></body></html>";
        assert_eq!(check_src(s_script_sq_only, &sq_only_val).len(), 1);
    }
}
